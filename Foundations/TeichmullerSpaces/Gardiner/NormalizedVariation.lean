/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.NormalizedKernel
public import Foundations.TeichmullerSpaces.Gardiner.SphereKernel
public import Foundations.TeichmullerSpaces.Gardiner.TentCorrection

@[expose] public section
/-! # The normalized ray and its first-variation integral

The formula is stated for arbitrary L∞ coefficients. The kernel is
integrable without a compact-support condition on the coefficient.
Two analytic obligations, the Cauchy representation for the actual
Sobolev solution and weighted convergence of its z derivative, are
isolated rather than assumed as axioms. -/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Manifold Thurston.Sphere OnePoint unitInterval
noncomputable section
namespace Teichmuller.Gardiner
open Surface.Beltrami Surface.SphereQuadratic

/-- The standard coefficient ray, extended by zero outside the disk. -/
def rayCoeff (η : Coeff) (t : ℝ) : Disk :=
  if h : ‖(t:ℂ) • η‖ < 1 then ⟨(t:ℂ) • η,mem_ball_zero_iff.mpr h⟩
  else ⟨0, Metric.mem_ball_self one_pos⟩

theorem rayCoeff_val {η : Coeff} {t : ℝ} (h : |t| * ‖η‖ < 1) :
    (rayCoeff η t).val = (t:ℂ) • η := by
  have b : ‖(t:ℂ) • η‖ < 1 := by simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs] using h
  rw [rayCoeff,dite_eq_left b]

theorem rayCoeff_zero (η : Coeff) : (rayCoeff η 0).val = 0 := by
  simp [rayCoeff]

def rayMap (η : Coeff) (t : ℝ) : Y ≃ₜ Y := (solution (rayCoeff η t)).val

def rayAffine (η : Coeff) (t : ℝ) (z : ℂ) : ℂ :=
  planeSolution (rayCoeff η t) z

theorem rayMap_zero (η : Coeff) : rayMap η 0 = Homeomorph.refl Y := by
  symm
  apply unique_solution (μ := rayCoeff η 0) _ ⟨rfl,rfl,rfl⟩
  refine ⟨⟨1,RingQC.ofFT (Surface.FiniteType.RingQC.refl _) positiveId⟩,?_⟩
  rw [rayCoeff_zero]
  have e : affine (Homeomorph.refl Y) = id := by ext z; simp [affine]
  unfold Equation
  rw [e]
  filter_upwards [Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ)] with z hz
  refine ⟨differentiableAt_id,?_⟩
  change (0 : Coeff) z = 0 at hz
  simp [dbar,dz,Complex.I_mul_I]

theorem rayAffine_zero (η : Coeff) (z : ℂ) : rayAffine η 0 z = z := by
  change south (rayMap η 0 z) = z
  rw [rayMap_zero]
  exact south_coe z

theorem rayMap_finite (η : Coeff) (t : ℝ) (z : ℂ) :
    rayMap η t z = (rayAffine η t z : Y) :=
  (south.left_inv (finite_image (normalized (rayCoeff η t)).2.2 z)).symm

/-- The full desired first-variation theorem, not an axiom. -/
def RayFirstVariation (η : Coeff) : Prop :=
  ∀ w : ℂ, HasDerivAt (fun t : ℝ => rayAffine η t w) (rayVelocity η w) 0

/-- The real parameter family is jointly continuous on a short ray. -/
def RayJointContinuous (η : Coeff) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t ≤ r →
    Continuous (fun z : I × Y => rayMap η ((z.1:ℝ)*t) z.2)

/-- A normalized ray has fixed anchor points independently of any
parameter differentiability. -/
theorem ray_firstVariation_zero (η : Coeff) :
    HasDerivAt (fun t : ℝ => rayAffine η t 0) (rayVelocity η 0) 0 := by
  rw [rayVelocity_zero]
  have eq : (fun t : ℝ => rayAffine η t 0) = fun _ => (0:ℂ) := by
    funext t
    change south ((solution (rayCoeff η t)).val ((0:ℂ):Y)) = 0
    rw [(normalized (rayCoeff η t)).1,south_coe]
  rw [eq]
  exact hasDerivAt_const _ _

theorem ray_firstVariation_one (η : Coeff) :
    HasDerivAt (fun t : ℝ => rayAffine η t 1) (rayVelocity η 1) 0 := by
  rw [rayVelocity_one]
  have eq : (fun t : ℝ => rayAffine η t 1) = fun _ => (1:ℂ) := by
    funext t
    change south ((solution (rayCoeff η t)).val ((1:ℂ):Y)) = 1
    rw [(normalized (rayCoeff η t)).2.1,south_coe]
  rw [eq]
  exact hasDerivAt_const _ _

theorem ray_firstVariation_trivial : RayFirstVariation (0:Coeff) := by
  intro w
  have e (t : ℝ) : rayCoeff (0:Coeff) t = rayCoeff 0 0 := by
    apply Subtype.ext
    simp [rayCoeff]
  have eq : (fun t : ℝ => rayAffine 0 t w) = fun _ => w := by
    funext t
    change planeSolution (rayCoeff 0 t) w = w
    rw [e]
    exact rayAffine_zero 0 w
  have vel : rayVelocity 0 w = 0 := by
    unfold rayVelocity
    have z : (∫ z : ℂ, (0:Coeff) z * normalizedKernel w z) = 0 := by
      rw [← integral_zero (α := ℂ) (G := ℂ)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ)] with x h
      change (0:Coeff) x = 0 at h
      simp
    rw [z,mul_zero]
  rw [vel,eq]
  exact hasDerivAt_const _ _

/-- The normalized representation for the true solution, to be derived
from its weak Beltrami equation by a Cauchy–Green formula. -/
def RayCauchyRepresentation (η : Coeff) : Prop :=
  ∀ w : ℂ, ∀ᶠ t : ℝ in 𝓝[≠] 0,
    rayAffine η t w - w =
      (t:ℂ) * (-(1/(Real.pi:ℂ)) * ∫ z : ℂ,
        η z * normalizedKernel w z * dz (fderiv ℝ (rayAffine η t) z))

/-- Weighted convergence of the true z derivative, including control
near the three poles and at infinity. -/
def RayWeightedDerivativeConvergence (η : Coeff) : Prop :=
  ∀ w : ℂ, Tendsto
    (fun t : ℝ => ∫ z : ℂ, η z * normalizedKernel w z * dz (fderiv ℝ (rayAffine η t) z))
    (𝓝[≠] 0) (𝓝 (∫ z : ℂ, η z * normalizedKernel w z))

/-- Reduce the normalized first variation to the actual Cauchy
representation and weighted derivative convergence. -/
theorem ray_firstVariation_of_representation (η : Coeff)
    (rep : RayCauchyRepresentation η) (conv : RayWeightedDerivativeConvergence η) :
    RayFirstVariation η := by
  intro w
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  rw [rayAffine_zero]
  have lim := (conv w).const_mul (-(1/(Real.pi:ℂ)))
  apply lim.congr'
  filter_upwards [rep w,self_mem_nhdsWithin] with t ht hn
  have nt : t ≠ 0 := hn
  have nc : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr nt
  simp only [zero_add,ht,Complex.real_smul]
  rw [Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ nc,one_mul]

/-- The annihilator condition turns the first variation at each finite
marked point into a zero derivative, using the exact polynomial kernel. -/
theorem ray_zero_at_marks {P : Set Y} (hp : P.Finite) (hi : ∞ ∈ P)
    (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp) (η : Coeff)
    (ann : ∀ q : Q P, sphereTest η q = 0) (var : RayFirstVariation η)
    {w : ℂ} (hw : w ∈ nodes hp) :
    HasDerivAt (fun t : ℝ => rayAffine η t w) (0:ℂ) 0 := by
  have v : rayVelocity η w = 0 := by
    unfold rayVelocity normalizedKernel
    rw [normalized_kernel_zero hp hi h0 h1 hw η ann,mul_zero]
  exact v ▸ var w

end Teichmuller.Gardiner
end
