/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.WeakPasting
public import Foundations.Quasiconformal.Weyl.ChartRatio
public import Foundations.Quasiconformal.Rings.ConjugateRing
public import Foundations.Quasiconformal.Beltrami.PlanePatch
public import Foundations.Quasiconformal.Weyl.SobolevStokes
public import Foundations.Quasiconformal.Weyl.RingRegularity

@[expose] public section
open Quasiconformal.Rings
/-! # Analytic quasiconformality and its sharp geometric characterization

The analytic condition is stated in holomorphic plane parameters, allowing
branched and constant parameters as well as coordinate charts. It is the
local W^{1,2} condition with the a.e. Wirtinger inequality, in a version
stable under holomorphic precomposition. Weak derivatives are represented
by the a.e. classical differential. Reflections accommodate the unoriented
ring convention. No existence of a straightening map is assumed here.
-/
open Surface Thurston Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff
noncomputable section
namespace Surface
open Beltrami
namespace Weyl

/-- Local Sobolev regularity and the analytic distortion inequality. -/
def AnalyticPatch (k : ℝ) (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  Sobolev D f (fun z => fderiv ℝ f z 1) (fun z => fderiv ℝ f z I) ∧
  ∀ᵐ z : ℂ, z ∈ D → DifferentiableAt ℝ f z ∧
    ‖dbar (fderiv ℝ f z)‖ ≤ k * ‖dz (fderiv ℝ f z)‖

end Weyl

namespace FiniteType
open Weyl

/-- Analytic K-quasiconformality, including either orientation as in RingQC.
The test in arbitrary holomorphic parameters expresses holomorphic
pullback stability of the local Sobolev formulation. -/
def AnalyticQC {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] (K : ℝ) (g : X ≃ₜ Z) : Prop :=
  1 ≤ K ∧ ∀ (D : Set ℂ), IsOpen D → IsPreconnected D →
    ∀ (p : ℂ → X), MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D →
      ∃ b : Bool, ∀ y : Z,
        AnalyticPatch ((K-1)/(K+1)) (D ∩ (g ∘ p) ⁻¹' (chartAt ℂ y).source)
          (chartValue (g ∘ p) b y)

end FiniteType

namespace Weyl

/-- The local ratio of the two derivatives, with zero at degeneracy. -/
theorem AnalyticPatch.coefficient {k : ℝ} {D : Set ℂ} {f : ℂ → ℂ}
    (op : IsOpen D) (hk : 0 ≤ k) (lt : k < 1) (h : AnalyticPatch k D f) :
    ∃ μ : Coeff, ‖μ‖ ≤ k ∧ ∀ᵐ z : ℂ, z ∈ D →
      μ z = dbar (fderiv ℝ f z) / dz (fderiv ℝ f z) ∧
      dbar (fderiv ℝ f z) = μ z * dz (fderiv ℝ f z) := by
  obtain ⟨μ,le,r⟩ := h.1.ratio op hk lt (h.2.mono fun _ b hz => (b hz).2)
  refine ⟨μ.val,le,?_⟩
  filter_upwards [r,h.2] with z e l hz
  have ez : μ.val z = dbar (fderiv ℝ f z) / dz (fderiv ℝ f z) := e hz
  refine ⟨ez,?_⟩
  by_cases d : dz (fderiv ℝ f z) = 0
  · have b := (l hz).2
    rw [d,norm_zero,mul_zero] at b
    rw [d,mul_zero]
    exact norm_le_zero_iff.mp b
  rw [ez,div_mul_cancel₀ _ d]

/-- Straightening of a possibly non-injective analytic patch. The proved
weak Weyl factorization, rather than injectivity of the numerator, is used. -/
theorem AnalyticPatch.straighten {k : ℝ} {D : Set ℂ} {f : ℂ → ℂ}
    (op : IsOpen D) (cf : ContinuousOn f D) (h : AnalyticPatch k D f)
    (ν : Disk)
    (eq : ∀ᵐ z : ℂ, z ∈ D → dbar (fderiv ℝ f z) = ν.val z * dz (fderiv ℝ f z)) :
    ∀ z ∈ D, DifferentiableAt ℂ (f ∘ (planeSolution ν).symm) (planeSolution ν z) := by
  let g := planeSolution ν
  obtain ⟨K,q,cg,ig⟩ := plane_patch ν (D := D) differentiableOn_id (injOn_id _)
  change Quasiconformal.Rings.RingOn K D g at q
  apply h.1.factor op cf (q.admissible op cg ig) g.injective.injOn
    (fun ou _ => g.isOpenMap _ ou)
    (w := f ∘ g.symm) (by intro z _; simp) (μ := ν.val)
  filter_upwards [eq,ae_bound ν.val,(solves ν).2] with z a b c hz
  exact ⟨b.trans_lt (mem_ball_zero_iff.mp ν.property),a hz,c.2⟩

/-- Reflection of the plane, if the orientation requires it. -/
def analyticReflection (b : Bool) : ℂ ≃ₜ ℂ :=
  if b then Complex.conjCLE.toHomeomorph else Homeomorph.refl ℂ

private theorem hol_chart {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {p : ℂ → Z} {x : ℂ} (y : Z) (b : Bool) (g : ℂ ≃ₜ ℂ)
    (d : DifferentiableAt ℂ (chartValue p b y ∘ g.symm) (g x)) :
    DifferentiableAt ℂ (chartAt ℂ y ∘ p ∘ g.symm ∘ (analyticReflection b).symm)
      (analyticReflection b (g x)) := by
  cases b
  · exact d
  · change DifferentiableAt ℂ ((fun z => star ((chartAt ℂ y) (p z))) ∘ g.symm) (g x) at d
    change DifferentiableAt ℂ (fun z => (chartAt ℂ y) (p (g.symm (star z)))) (star (g x))
    simpa only [Function.comp_def,star_star] using d.star_star

open Thurston.Sphere in
open scoped Thurston.Sphere OnePoint in
/-- The sharp ring bound on the normalized sphere solution restricts to
the affine plane without any loss. -/
theorem plane_solution_sharp (ν : Disk) :
    Surface.FiniteType.RingQC ((1 + ‖ν.val‖) / (1 - ‖ν.val‖)) (planeSolution ν) := by
  let p : ℂ → Y := south.symm
  have ds : OpenPartialHomeomorph.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) south := by
    rw [← chart_coe 0]
    exact mdifferentiable_chart _
  have dh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p univ := by
    apply ds.2.mono
    intro z _
    have e := south.map_source (show (↑z : Y) ∈ south.source by
      rw [south_source]; exact OnePoint.coe_ne_infty _)
    rwa [south_coe] at e
  have ip : InjOn p univ := fun _ _ _ _ e => OnePoint.coe_injective e
  have q := SphereQuadratic.RingQC.toFT (solution_dilatation ν).1
  have chk := q.patch dh ip ((0 : ℂ) : Y)
  rw [chart_coe] at chk
  have r : Quasiconformal.Rings.RingOn ((1 + ‖ν.val‖) / (1 - ‖ν.val‖)) univ (planeSolution ν) :=
    (chk (fun z _ => finite_image (normalized ν).2.2 z)).1
  exact ⟨r.1,fun A => r.2 A (subset_univ _)⟩

end Weyl

open Weyl
/-- Planar-domain Stoïlow factorization, with the original sharp K and
without injectivity or finite-fiber assumptions on the holomorphic map.
The sole analytic inputs are the sharp characterization of QC and MRMT;
the weak factorization and coefficient gluing are proved theorems. -/
theorem Weyl.analytic_stoilow_factorization {X Z : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {K : ℝ} (g : X ≃ₜ Z) (qc : Surface.FiniteType.AnalyticQC K g)
    {U : Set ℂ} (op : IsOpen U) (conn : IsPreconnected U)
    (f : ℂ → X) (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) :
    ∃ e : ℂ ≃ₜ ℂ, Surface.FiniteType.RingQC K e ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ f ∘ e.symm) (e '' U) := by
  let k := (K - 1) / (K + 1)
  have kp : 0 < K + 1 := by linarith [qc.1]
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr qc.1) kp.le
  have lt : k < 1 := (div_lt_iff₀ kp).mpr (by linarith)
  obtain ⟨b,test⟩ := qc.2 U op conn f hol
  let p := g ∘ f
  have c : ContinuousOn p U := g.continuous.comp_continuousOn hol.continuousOn
  let V (y : Z) := U ∩ p ⁻¹' (chartAt ℂ y).source
  have o (y : Z) : IsOpen (V y) := c.isOpen_inter_preimage op (chartAt ℂ y).open_source
  have cc (y : Z) : ContinuousOn (chartValue p b y) (V y) := by
    have m : MapsTo p (V y) (chartAt ℂ y).source := fun _ h => h.2
    have a := (chartAt ℂ y).continuousOn.comp (c.mono inter_subset_left) m
    cases b
    · exact a
    · exact a.star
  choose r le eq using fun y => AnalyticPatch.coefficient (o y) hk lt (test y)
  obtain ⟨ν,lm,join⟩ := glue_coefficient o hk lt le (by
    intro i j
    filter_upwards [eq i,eq j,(test i).2,(test j).2] with z a d di dj hi hj
    rw [(a hi).1,(d hj).1]
    exact chart_ratio (c.continuousAt (op.mem_nhds hi.1)) b i j hi.2 hj.2 (di hi).1 (dj hj).1)
  let h := planeSolution ν
  let t := analyticReflection b
  let e := h.trans t
  have mono : (1 + ‖ν.val‖) / (1 - ‖ν.val‖) ≤ (1 + k) / (1 - k) := by
    rw [div_le_div_iff₀ (by linarith : 0 < 1 - ‖ν.val‖) (by linarith : 0 < 1 - k)]
    nlinarith
  have ke : (1 + k) / (1 - k) = K := by
    dsimp [k]
    field_simp; ring
  have qr := (plane_solution_sharp ν).mono (mono.trans_eq ke)
  have r' : Quasiconformal.Rings.RingOn K univ h := ⟨qr.1,fun A _ => qr.2 A⟩
  have s : Quasiconformal.Rings.RingOn K univ e := by
    cases b
    · exact r'
    · exact r'.conj
  refine ⟨e,⟨s.1,fun A => s.2 A (subset_univ _)⟩,?_⟩
  change MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (p ∘ h.symm ∘ t.symm) ((t ∘ h) '' U)
  rintro _ ⟨x,hx,rfl⟩
  let F := p ∘ h.symm ∘ t.symm
  have ev : (h.symm ∘ t.symm) (t (h x)) = x := by simp
  have cx : ContinuousAt F (t (h x)) := (c.continuousAt (op.mem_nhds hx)).comp_of_eq
    (h.symm.continuous.comp t.symm.continuous).continuousAt ev
  have m : F (t (h x)) ∈ (chartAt ℂ (p x)).source := by
    change p ((h.symm ∘ t.symm) (t (h x))) ∈ _
    rw [ev]
    exact mem_chart_source _ _
  have dx := AnalyticPatch.straighten (o (p x)) (cc (p x)) (test (p x)) ν (by
    filter_upwards [join (p x),eq (p x)] with z a l hz
    rw [a hz]
    exact (l hz).2) x ⟨hx,mem_chart_source _ _⟩
  exact ((inCharts (f := F) (p := t (h x)) (mem_chart_source _ _) m).mpr
    ⟨cx,hol_chart (p x) b h dx⟩).mdifferentiableWithinAt

end Surface
end
