/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
/-!
# Douady–Hubbard §6, pp. 276–283

The metric has curvature −4. We give a hyperbolic surface by a holomorphic
universal covering from the upper half-plane. All distances and geodesics
below are defined on that plane before projection. In particular there is
no auxiliary assumption about which curves are geodesics.

Lengths of closed geodesics are primitive periods. Equality of
unoriented geodesics means equality of images.
-/

open Set
open scoped Manifold ContDiff
noncomputable section
namespace Surface

namespace Collar

def halfPlane : Set ℂ := {z | 0 < z.im}

/-- Distance for |dz|/(2 Im z), used only on the upper half-plane. -/
def planeDist (z w : ℂ) : ℝ :=
  Real.arsinh (‖z - w‖ / (2 * Real.sqrt (z.im * w.im)))

structure GeodesicLine where
  point : ℝ → ℂ
  continuous : Continuous point
  upper : ∀ t, point t ∈ halfPlane
  unitSpeed : ∀ s t, planeDist (point s) (point t) = |s - t|

/-- The values of the projection outside the half-plane are irrelevant. -/
structure Cover (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] where
  proj : ℂ → X
  covering : IsCoveringMap (fun z : ↥halfPlane => proj z)
  onto : ∀ x : X, ∃ z ∈ halfPlane, proj z = x
  holomorphic : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) proj halfPlane

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A parametrized closed geodesic, possibly with self-intersections. -/
structure ClosedGeodesic (C : Cover X) where
  liftLine : GeodesicLine
  length : ℝ
  pos : 0 < length
  periodic : Function.Periodic (C.proj ∘ liftLine.point) length
  primitive : ∀ t : ℝ, 0 < t → Function.Periodic (C.proj ∘ liftLine.point) t → length ≤ t

variable {C : Cover X}

theorem GeodesicLine.injective (g : GeodesicLine) : Function.Injective g.point := by
  intro s t he
  have hs := g.unitSpeed s t
  rw [he, g.unitSpeed t t, sub_self, abs_zero] at hs
  exact sub_eq_zero.mp (abs_eq_zero.mp hs.symm)

namespace ClosedGeodesic

def path (g : ClosedGeodesic C) : ℝ → X := C.proj ∘ g.liftLine.point

def trace (g : ClosedGeodesic C) : Set X := Set.range g.path

def Simple (g : ClosedGeodesic C) : Prop := Set.InjOn g.path (Set.Ico 0 g.length)

/-- Equal or opposite tangent germs are excluded at the double point. -/
def CrossesItself (g : ClosedGeodesic C) : Prop :=
  ∃ s t : ℝ, g.path s = g.path t ∧
    (∃ u : ℝ, g.path (s + u) ≠ g.path (t + u)) ∧
    (∃ u : ℝ, g.path (s + u) ≠ g.path (t - u))

def EqualOrDisjoint (a b : ClosedGeodesic C) : Prop :=
  a.trace = b.trace ∨ Disjoint a.trace b.trace

/-- A closed geodesic on a surface without orbifold points cannot
backtrack. A reflection of its parameter has a fixed point, hence the
two lifts through that point would coincide. -/
theorem noBacktracking (g : ClosedGeodesic C) (s t : ℝ) (hne : s ≠ t) :
    ∃ u : ℝ, g.path (s + u) ≠ g.path (t - u) := by
  by_contra! h
  let F : ℝ → ↥halfPlane := fun r => ⟨g.liftLine.point r, g.liftLine.upper r⟩
  have hc : Continuous F := g.liftLine.continuous.subtype_mk _
  have he : (fun u => F (s + u)) = (fun u => F (t - u)) := by
    apply C.covering.eq_of_comp_eq
      (hc.comp (continuous_const.add continuous_id))
      (hc.comp (continuous_const.sub continuous_id)) _ ((t - s) / 2)
    · change F (s + (t - s) / 2) = F (t - (t - s) / 2)
      exact congrArg F (by ring)
    · exact funext h
  apply hne
  apply g.liftLine.injective
  have h0 := congrFun he 0
  simp only [add_zero, sub_zero] at h0
  exact congrArg Subtype.val h0

theorem simple_of_noCrossing (g : ClosedGeodesic C) (hn : ¬ g.CrossesItself) :
    g.Simple := by
  have noRepeat (s t : ℝ) (hs : 0 ≤ s) (ht : t < g.length) (hlt : s < t)
      (he : g.path s = g.path t) : False := by
    refine hn ⟨s, t, he, ?_, g.noBacktracking s t hlt.ne⟩
    by_contra! h
    have per : Function.Periodic g.path (t - s) := by
      intro x
      convert (h (x - s)).symm using 2 <;> ring
    linarith [g.primitive _ (sub_pos.mpr hlt) per]
  intro s hs t ht he
  rcases lt_trichotomy s t with h | h | h
  · exact (noRepeat s t hs.1 ht.2 h he).elim
  · exact h
  · exact (noRepeat t s ht.1 hs.2 h he.symm).elim

end ClosedGeodesic

/-- In the strip |Im w| < π/4 use z = i exp(2w). Its real axis
projects to the equator of the cylinder with horizontal period l. -/
def axis (t : ℝ) : ℂ := Complex.I * (Real.exp (2 * t) : ℂ)

/-- The two coordinates record direction and log-radius modulo 2l.
On the half-plane the fibres are the orbits of z ↦ exp(2l) z. -/
def cylinder (l : ℝ) (z : ℂ) : ℂ × ℂ :=
  (z / (‖z‖ : ℂ), Complex.exp (Complex.I * (Real.pi * Real.log ‖z‖ / l : ℝ)))

/-- The collar half-width η, in the normalization of Fig. 1. -/
def eta (l : ℝ) : ℝ := Real.arsinh (Real.sinh l)⁻¹ / 2

/-- Euclidean depth r of the arc in Fig. 1. In half-plane coordinates
its endpoints are −1 and −exp(2l). Its extremal ray has angular
deviation 2r from the negative real axis. -/
def depth (l : ℝ) : ℝ := Real.arctan (Real.exp l) - Real.pi / 4

/-- Height divided by circumference in the strip model. -/
def collarModulus (l : ℝ) : ℝ := Real.pi / (2*l) - 2 * depth l / l

def shortLimit : ℝ := Real.log (Real.sqrt 2 + 1)

def band (l : ℝ) : Set ℂ :=
  {z ∈ halfPlane | ∃ t : ℝ, planeDist z (axis t) < eta l}

def PlaneIsometry (f : ℂ → ℂ) : Prop :=
  Set.BijOn f halfPlane halfPlane ∧
  ∀ z ∈ halfPlane, ∀ w ∈ halfPlane, planeDist (f z) (f w) = planeDist z w

/-- After a hyperbolic change of coordinates, the cover on the band
has precisely the identifications of the model annulus. Thus the induced
local isometry of the quotient band is injective. -/
def IsModelCollar (g : ClosedGeodesic C) (U : Set X) : Prop :=
  IsOpen U ∧ ∃ f : ℂ → ℂ, PlaneIsometry f ∧
    (∀ t : ℝ, C.proj (f (axis t)) = g.path t) ∧
    U = (C.proj ∘ f) '' band g.length ∧
    ∀ z ∈ band g.length, ∀ w ∈ band g.length,
      (C.proj (f z) = C.proj (f w) ↔ cylinder g.length z = cylinder g.length w)

def ShortSeparation (L : ℝ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] (D : Cover Y) (a b : ClosedGeodesic D),
      a.length < L → b.length < L → a.EqualOrDisjoint b

end Collar

open Collar

/-- DH Lemma 6.2, p. 278. The Euclidean depth is less than half a period. -/
theorem lemma_6_2 {l : ℝ} (hl : 0 < l) : depth l < l / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun t => Real.arctan (Real.exp t))
      (1 / (1 + Real.exp x ^ 2) * Real.exp x) x :=
    (Real.hasDerivAt_exp x).arctan
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope
    (fun t => Real.arctan (Real.exp t))
    (fun t => 1 / (1 + Real.exp t ^ 2) * Real.exp t)
    hl (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have hx' : 1 < Real.exp x := by simpa using Real.exp_lt_exp.mpr hx.1
  have hd' : 1 / (1 + Real.exp x ^ 2) * Real.exp x < 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hx')]
  rw [he, Real.exp_zero, Real.arctan_one, sub_zero] at hd'
  unfold depth
  linarith [(div_lt_iff₀ hl).mp hd']

theorem proposition_6_1_b : StrictAntiOn eta (Set.Ioi 0) := by
  intro l hl k hk hlk
  apply div_lt_div_of_pos_right _ (by norm_num : (0 : ℝ) < 2)
  exact Real.arsinh_strictMono ((inv_lt_inv₀ (Real.sinh_pos_iff.mpr hk)
    (Real.sinh_pos_iff.mpr hl)).mpr (Real.sinh_strictMono hlk))

/-- Log-radius is horizontal position in the strip, in curvature −4. -/
def Collar.logRadius (z : ℂ) : ℝ := Real.log ‖z‖ / 2

namespace Collar

theorem Semicircle.dist_nonneg (z w : ℂ) : 0 ≤ planeDist z w :=
  Real.arsinh_nonneg_iff.mpr (by positivity)

theorem cylinder_second {l : ℝ} (hl : 0 < l) (z w : ℂ) :
    (cylinder l z).2 = (cylinder l w).2 ↔ ∃ n : ℤ, logRadius z = logRadius w + n*l := by
  unfold cylinder logRadius
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    have hi := congrArg Complex.im h
    simp [Complex.mul_im, Complex.mul_re] at hi
    field_simp at hi
    linarith
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    have eq : Real.log ‖z‖ = Real.log ‖w‖ + 2 * n * l := by linarith
    rw [eq]
    push_cast
    field_simp

end Collar

theorem proposition_6_1_c {l : ℝ} (hl : 0 < l) :
    Real.pi / (2*l) - 1 < collarModulus l ∧ collarModulus l < Real.pi / (2*l) := by
  have h : 0 < depth l := by
    unfold depth
    rw [sub_pos, ← Real.arctan_one, Real.arctan_lt_arctan_iff]
    simpa using Real.exp_lt_exp.mpr hl
  have ht : 2 * depth l / l < 1 := (div_lt_iff₀ hl).mpr (by linarith [lemma_6_2 hl])
  have hp : 0 < 2 * depth l / l := by positivity
  unfold collarModulus
  constructor <;> linarith

theorem eta_formulas {l : ℝ} (hl : 0 < l) :
    0 < eta l ∧ Real.sinh (2 * eta l) * Real.sinh l = 1 ∧
      Real.cosh (2 * eta l) * Real.sinh l = Real.cosh l := by
  have p := Real.sinh_pos_iff.mpr hl
  have s : Real.sinh (2 * eta l) * Real.sinh l = 1 := by
    unfold eta
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.sinh_arsinh, inv_mul_cancel₀ p.ne']
  refine ⟨half_pos (Real.arsinh_pos_iff.mpr (inv_pos.mpr p)), s, ?_⟩
  have e : (Real.cosh (2 * eta l) * Real.sinh l)^2 = (Real.cosh l)^2 := by
    rw [mul_pow, Real.cosh_sq, Real.cosh_sq, add_mul, ← mul_pow, s]
    ring
  nlinarith [Real.cosh_pos l, mul_pos (Real.cosh_pos (2 * eta l)) p]

end Surface
end
