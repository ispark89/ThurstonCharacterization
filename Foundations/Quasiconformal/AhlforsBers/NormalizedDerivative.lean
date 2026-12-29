/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.LocalizedSolution

@[expose] public section
/-! # Identification of the analytic candidate's first variation integral -/
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers
open Metric Teichmuller.Gardiner

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
  [ENNReal.HolderConjugate (ENNReal.ofReal q) p]

private theorem kernel_identity (w z : ℂ) (z0 : z ≠ 0) (z1 : z ≠ 1) (zw : z ≠ w) :
    (z-w)⁻¹ - z⁻¹ - w*((z-1)⁻¹-z⁻¹) = normalizedKernel w z := by
  unfold normalizedKernel
  field_simp [sub_ne_zero.mpr z1,sub_ne_zero.mpr zw]
  ring

/-- Quotient normalization converts three principal Cauchy evaluations
into the exact normalized three-pole kernel from v78. -/
theorem normalizedDerivative_eq_cauchyEval (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2)
    (η : Coeff) :
    normalizedDerivative (p := p) R w hq q2 η =
      cauchyEval w hq q2 (diskForcing p R η) := by
  let h : PlaneLp p := diskForcing p R η
  let k (a z : ℂ) := h z * diskKernel R a z
  have i (a : ℂ) : Integrable (k a) := by
    have b := (diskKernel_memLp R a hq q2).integrable_mul (Lp.memLp h)
    exact b.congr (Eventually.of_forall fun z => by
      change diskKernel R a z * h z = h z * diskKernel R a z
      exact mul_comm _ _)
  have i0 := i 0
  have i1 := i 1
  have iw := i w
  have e : ∫ z : ℂ, k w z - k 0 z - w*(k 1 z - k 0 z) =
      ∫ z : ℂ, h z * normalizedKernel w z := by
    apply integral_congr_ae
    have off : ∀ᵐ z : ℂ, z ∉ ({0,1,w}:Set ℂ) := by
      rw [ae_iff]
      simpa only [not_not,ofPred_mem_eq] using (by simp : ({0,1,w}:Set ℂ).Finite).measure_zero volume
    filter_upwards [off,diskForcing_ae p R η] with z hz hf
    have z0 : z ≠ 0 := fun e => hz (by simp [e])
    have z1 : z ≠ 1 := fun e => hz (by simp [e])
    have zw : z ≠ w := fun e => hz (by simp [e])
    by_cases mem : z ∈ ball (0:ℂ) R
    · simp only [k,diskKernel,indicator_of_mem mem,sub_zero]
      calc
        _ = h z * ((z-w)⁻¹ - z⁻¹ - w*((z-1)⁻¹-z⁻¹)) := by ring
        _ = _ := by rw [kernel_identity w z z0 z1 zw]
    · have hzero : h z = 0 := by
        change diskForcing p R η z = 0
        simpa [mem] using hf
      simp [k,hzero]
  have ee : (∫ z, k w z - k 0 z - w*(k 1 z-k 0 z)) =
      (∫ z, k w z) - (∫ z, k 0 z) - w*((∫ z, k 1 z) - ∫ z, k 0 z) := by
    have iW : Integrable (fun z => k w z - k 0 z) := iw.sub i0
    have iO : Integrable (fun z => k 1 z - k 0 z) := i1.sub i0
    rw [integral_sub iW (iO.const_mul w),integral_sub iw i0,
      integral_const_mul,integral_sub i1 i0]
  simp only [normalizedDerivative,sub_apply,smul_apply,smul_eq_mul,principalDerivative,
    comp_apply,principalEval_apply,cauchyEval_apply]
  change -(1/(Real.pi:ℂ)) * (∫ z, k w z) - -(1/(Real.pi:ℂ)) * (∫ z, k 0 z) -
    w * (-(1/(Real.pi:ℂ)) * (∫ z, k 1 z) - -(1/(Real.pi:ℂ)) * (∫ z, k 0 z)) =
      -(1/(Real.pi:ℂ)) * (∫ z, h z * normalizedKernel w z)
  rw [← e,ee]
  ring

/-- The actual Fréchet derivative of the constructed normalized
candidate, in every localized coefficient direction. -/
theorem normalizedCandidate_derivative_cauchy (T : PlaneLp p →L[ℂ] PlaneLp p)
    (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) :
    HasFDerivAt (normalizedCandidate T R w hq q2)
      ((cauchyEval w hq q2).comp (diskForcing p R)) 0 := by
  apply (normalizedCandidate_derivative_zero T R w hq q2).congr_fderiv
  apply ContinuousLinearMap.ext
  intro η
  exact normalizedDerivative_eq_cauchyEval R w hq q2 η

/-- The linear functional for the localized forcing is literally the
normalized Cauchy velocity of the localized L∞ coefficient from v78. -/
theorem cauchyEval_diskForcing_eq_rayVelocity (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2)
    (η : Coeff) :
    cauchyEval w hq q2 (diskForcing p R η) = rayVelocity (diskCoeff R η) w := by
  rw [cauchyEval_apply,rayVelocity]
  congr 1

end Quasiconformal.AhlforsBers
end
