/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.NormalizedVariation
public import Foundations.Quasiconformal.Weyl.WeakParts

@[expose] public section
/-! # Weak equation of the normalized coefficient ray

The weak equation of the actual MRMT solution, obtained from the existing
local Sobolev integration by parts. This is the equation to which the
normalized Cauchy–Green representation must be applied. -/
open Surface Set Filter MeasureTheory Topology
noncomputable section
namespace Teichmuller.Gardiner
open Surface.Beltrami Surface.SphereQuadratic Surface.Weyl

theorem ray_beltrami_ae (η : Coeff) {t : ℝ} (ht : |t| * ‖η‖ < 1) :
    ∀ᵐ z : ℂ, dbar (fderiv ℝ (rayAffine η t) z) =
      (t:ℂ) * η z * dz (fderiv ℝ (rayAffine η t) z) := by
  have e := (solves (rayCoeff η t)).2
  rw [rayCoeff_val ht] at e
  filter_upwards [e,Lp.coeFn_smul (t:ℂ) η] with z eq c
  exact eq.2.trans (by rw [c,Pi.smul_apply,smul_eq_mul]; rfl)

/-- The exact weak Beltrami identity, with its parameter made explicit. -/
theorem ray_weak_equation (η : Coeff) {t : ℝ} (ht : |t| * ‖η‖ < 1)
    (φ : ℂ → ℂ) (smooth : ContDiff ℝ 1 φ) (cp : HasCompactSupport φ) :
    (∫ z : ℂ, rayAffine η t z * barD φ z) =
      -(2*(t:ℂ)) * ∫ z : ℂ, η z * dz (fderiv ℝ (rayAffine η t) z) * φ z := by
  have ad : Admissible univ (rayAffine η t) := plane_admissible (rayCoeff η t)
  have h := ad.ibp isOpen_univ φ smooth cp (subset_univ _)
  simp only [Measure.restrict_univ] at h
  rw [h,← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ray_beltrami_ae η ht] with z e
  have eq : barD (rayAffine η t) z =
      2 * dbar (fderiv ℝ (rayAffine η t) z) := by
    unfold barD dbar
    ring
  rw [eq,e]
  ring

private theorem ray_test_integrable (η : Coeff) (t : ℝ)
    (φ : ℂ → ℂ) (smooth : ContDiff ℝ 1 φ) (cp : HasCompactSupport φ) :
    Integrable (fun z : ℂ => rayAffine η t z * barD φ z) := by
  have ad : Admissible univ (rayAffine η t) := plane_admissible (rayCoeff η t)
  have x := (ad.partial_parts isOpen_univ φ smooth cp (subset_univ _) (norm_one (α := ℂ))).1
  have y := (ad.partial_parts isOpen_univ φ smooth cp (subset_univ _) Complex.norm_I).1
  simp only [IntegrableOn, Measure.restrict_univ] at x y
  apply (x.add (y.const_mul Complex.I)).congr
  apply Eventually.of_forall
  intro z
  change rayAffine η t z * fderiv ℝ φ z 1 +
      Complex.I * (rayAffine η t z * fderiv ℝ φ z Complex.I) =
      rayAffine η t z * barD φ z
  unfold barD
  ring


/-- The exact weak equation for the difference quotient. Its RHS still
contains the genuine derivative of the ray, so passing to the limit
requires analytic estimates rather than a formal differentiation. -/
theorem ray_difference_weak_equation (η : Coeff) {t : ℝ}
    (ht : |t| * ‖η‖ < 1) (nt : t ≠ 0)
    (φ : ℂ → ℂ) (smooth : ContDiff ℝ 1 φ) (cp : HasCompactSupport φ) :
    (∫ z : ℂ, ((rayAffine η t z-z)/(t:ℂ)) * barD φ z) =
      -2 * ∫ z : ℂ, η z * dz (fderiv ℝ (rayAffine η t) z) * φ z := by
  have zero := ray_weak_equation η (t := 0) (by simp) φ smooth cp
  simp only [rayAffine_zero,Complex.ofReal_zero,mul_zero,neg_zero,zero_mul] at zero
  have i := ray_test_integrable η t φ smooth cp
  have j := ray_test_integrable η 0 φ smooth cp
  simp only [rayAffine_zero] at j
  have e : (fun z : ℂ => ((rayAffine η t z-z)/(t:ℂ)) * barD φ z) =
      fun z => (t:ℂ)⁻¹ * (rayAffine η t z * barD φ z - z * barD φ z) := by
    funext z
    ring
  rw [e,integral_const_mul,integral_sub i j,ray_weak_equation η ht φ smooth cp,zero,sub_zero]
  field_simp [Complex.ofReal_ne_zero.mpr nt]

end Teichmuller.Gardiner
end
