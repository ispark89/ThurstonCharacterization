/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.LocalizedBeurling
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
/-! # Differentiation under the regularized Cauchy integral. -/
open MeasureTheory Set Filter Topology Complex ContinuousLinearMap Metric
open scoped ENNReal ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Beltrami

theorem cauchyReg_fderiv_apply_bound {ε : ℝ} (hε : 0 < ε) (z v : ℂ) :
    ‖fderiv ℝ (cauchyReg ε) z v‖ ≤ 3 * ε⁻¹ * ‖v‖ := by
  have hd := regDen_pos hε z
  have hinner : |inner ℝ z v| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm _ _
  rw [cauchyReg_fderiv hε]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Complex.norm_conj, Real.norm_eq_abs, abs_inv, abs_of_pos hd,
    abs_div, abs_pow, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h1 : (regDen ε z)⁻¹ * ‖v‖ ≤ ε⁻¹ * ‖v‖ :=
    mul_le_mul_of_nonneg_right ((inv_le_inv₀ (regDen_pos hε z) hε |>.mpr (regDen_ge hε z).1)) (norm_nonneg _)
  have h2 : 2 * |inner ℝ z v| / (regDen ε z)^2 * ‖z‖ ≤ 2 * ε⁻¹ * ‖v‖ := by
    calc
      _ ≤ 2 * (‖z‖ * ‖v‖) / (regDen ε z)^2 * ‖z‖ := by gcongr
      _ = 2 * ‖v‖ * (‖z‖^2 / (regDen ε z)^2) := by ring
      _ ≤ 2 * ‖v‖ * (regDen ε z / (regDen ε z)^2) := by
        gcongr
        exact (regDen_ge hε z).2
      _ = 2 * ‖v‖ * (regDen ε z)⁻¹ := by field_simp
      _ ≤ 2 * ‖v‖ * ε⁻¹ := by gcongr; exact (regDen_ge hε z).1
      _ = _ := by ring
  linarith

def cauchyRegDeriv (ε : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (regDen ε z)⁻¹ • conjCLE.toContinuousLinearMap -
    ((2 / (regDen ε z)^2) • innerSL ℝ z).smulRight (conj z)

theorem cauchyRegDeriv_eq {ε : ℝ} (he : 0 < ε) (z : ℂ) :
    cauchyRegDeriv ε z = fderiv ℝ (cauchyReg ε) z := by
  ext v
  simp only [cauchyRegDeriv,sub_apply,smul_apply,smulRight_apply,ContinuousLinearEquiv.coe_coe,
    innerSL_apply_apply,cauchyReg_fderiv he]
  congr 1
  congr 1
  simp only [smul_eq_mul]
  ring

theorem cauchyRegDeriv_continuous {ε : ℝ} (he : 0 < ε) :
    Continuous (cauchyRegDeriv ε) := by
  have hd : Continuous (regDen ε) := by unfold regDen; fun_prop
  have hi : Continuous (fun z => (regDen ε z)⁻¹) := hd.inv₀ fun z => (regDen_pos he z).ne'
  have hh : Continuous (fun z => 2 / (regDen ε z)^2) :=
    continuous_const.div (hd.pow 2) fun z => pow_ne_zero _ (regDen_pos he z).ne'
  unfold cauchyRegDeriv
  fun_prop

theorem cauchyRegDeriv_norm {ε : ℝ} (he : 0 < ε) (z : ℂ) :
    ‖cauchyRegDeriv ε z‖ ≤ 3 * ε⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [cauchyRegDeriv_eq he]
  exact cauchyReg_fderiv_apply_bound he z v

def cauchySmooth (ε : ℝ) (h : ℂ → ℂ) (w : ℂ) : ℂ :=
  -(1/(Real.pi:ℂ)) * ∫ z : ℂ, cauchyReg ε (z-w) * h z

def cauchySmoothDerivIntegrand (ε : ℝ) (h : ℂ → ℂ) (w z : ℂ) : ℂ →L[ℝ] ℂ :=
  -(h z) • cauchyRegDeriv ε (z-w)

theorem cauchySmoothDerivIntegrand_integrable {ε : ℝ} (he : 0 < ε)
    {h : ℂ → ℂ} (hi : Integrable h) (w : ℂ) :
    Integrable (cauchySmoothDerivIntegrand ε h w) := by
  apply (hi.norm.const_mul (3*ε⁻¹)).mono'
  · exact hi.aestronglyMeasurable.neg.smul
      ((cauchyRegDeriv_continuous he).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  · exact Eventually.of_forall fun z => by
      rw [cauchySmoothDerivIntegrand,norm_smul,norm_neg]
      exact (mul_le_mul_of_nonneg_left (cauchyRegDeriv_norm he (z-w)) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem cauchySmooth_hasFDerivAt {ε : ℝ} (he : 0 < ε)
    {h : ℂ → ℂ} (hi : Integrable h) (w : ℂ) :
    HasFDerivAt (cauchySmooth ε h)
      (-(1/(Real.pi:ℂ)) • ∫ z : ℂ, cauchySmoothDerivIntegrand ε h w z) w := by
  have hderiv : HasFDerivAt (fun w : ℂ => ∫ z : ℂ, cauchyReg ε (z-w) * h z)
      (∫ z : ℂ, cauchySmoothDerivIntegrand ε h w z) w := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
      (bound := fun z => 3*ε⁻¹*‖h z‖) univ_mem
    · exact Eventually.of_forall fun w =>
        ((cauchyReg_differentiable he).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul hi.aestronglyMeasurable
    · exact hi.bdd_mul ((cauchyReg_differentiable he).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun z => norm_cauchyReg_le he _)
    · exact (cauchySmoothDerivIntegrand_integrable he hi w).aestronglyMeasurable
    · exact Eventually.of_forall fun z w _ => by
        rw [cauchySmoothDerivIntegrand,norm_smul,norm_neg]
        exact (mul_le_mul_of_nonneg_left (cauchyRegDeriv_norm he (z-w)) (norm_nonneg _)).trans_eq (mul_comm _ _)
    · exact hi.norm.const_mul _
    · exact Eventually.of_forall fun z w _ => by
        have hd := ((cauchyReg_differentiable he (z-w)).hasFDerivAt.comp w
          ((hasFDerivAt_const z w).sub (hasFDerivAt_id w))).mul_const (h z)
        apply hd.congr_fderiv
        ext v
        simp [cauchySmoothDerivIntegrand,cauchyRegDeriv_eq he,smul_eq_mul]
  apply (hderiv.const_smul (-(1/(Real.pi:ℂ)))).congr_of_eventuallyEq
  exact Eventually.of_forall fun _ => rfl

theorem cauchySmooth_continuous {ε : ℝ} (he : 0 < ε)
    {h : ℂ → ℂ} (hi : Integrable h) : Continuous (cauchySmooth ε h) :=
  (show Differentiable ℝ (cauchySmooth ε h) from fun w => (cauchySmooth_hasFDerivAt he hi w).differentiableAt).continuous

theorem cauchySmooth_fderiv_apply {ε : ℝ} (he : 0 < ε)
    {h : ℂ → ℂ} (hi : Integrable h) (w v : ℂ) :
    fderiv ℝ (cauchySmooth ε h) w v =
      (1/(Real.pi:ℂ)) * ∫ z : ℂ, fderiv ℝ (cauchyReg ε) (z-w) v * h z := by
  rw [(cauchySmooth_hasFDerivAt he hi w).fderiv,smul_apply,
    ContinuousLinearMap.integral_apply (cauchySmoothDerivIntegrand_integrable he hi w)]
  simp only [cauchySmoothDerivIntegrand,cauchyRegDeriv_eq he,smul_apply,smul_eq_mul,neg_mul,integral_neg,mul_neg,neg_neg]
  congr 1
  congr 1
  funext z
  ring

end Quasiconformal.AhlforsBers
end
