/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.LocalizedBeurling

@[expose] public section
/-! # Quantitative convergence of the regularized Cauchy kernel in Lᵠ. -/
open MeasureTheory Set Filter Topology Complex Metric
open scoped ENNReal ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers

def cauchyError (ε : ℝ) (z : ℂ) : ℂ := cauchyReg ε z - z⁻¹

theorem cauchyError_eq (ε : ℝ) (z : ℂ) (hz : z ≠ 0) (he : 0 < ε) :
    cauchyError ε z = -(ε / regDen ε z : ℝ) • z⁻¹ := by
  have h : z * conj z = (‖z‖^2:ℝ) := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hd : (regDen ε z : ℂ) ≠ 0 := by exact_mod_cast (regDen_pos he z).ne'
  unfold cauchyError cauchyReg
  rw [Complex.real_smul,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_neg,Complex.ofReal_div]
  field_simp [hz,hd]
  push_cast [regDen] at *
  linear_combination h

theorem cauchyError_bound_inv (ε : ℝ) (he : 0 < ε) (z : ℂ) :
    ‖cauchyError ε z‖ ≤ ‖z⁻¹‖ := by
  by_cases hz : z = 0
  · simp [hz,cauchyError,cauchyReg]
  rw [cauchyError_eq ε z hz he,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (div_pos he (regDen_pos he z))]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (regDen_pos he z)).mpr (regDen_ge he z).1)

theorem cauchyError_one_tail (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖cauchyError 1 z‖ ≤ (‖z‖^3)⁻¹ := by
  have hn : z ≠ 0 := by intro h; rw [h,norm_zero] at hz; linarith
  rw [cauchyError_eq 1 z hn one_pos,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (div_pos one_pos (regDen_pos one_pos z)),norm_inv,one_div,
    ← mul_inv]
  have hp : 0 < ‖z‖ := by linarith
  have hd := regDen_pos one_pos z
  apply (inv_le_inv₀ (by positivity : 0 < regDen 1 z * ‖z‖) (by positivity : 0 < ‖z‖^3)).mpr
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (regDen_ge one_pos z).2 (norm_nonneg _)

theorem cauchyError_measurable (ε : ℝ) : Measurable (cauchyError ε) := by
  unfold cauchyError cauchyReg regDen
  fun_prop

theorem cauchyError_one_memLp (q : ℝ) (hq : 1 ≤ q) (q2 : q < 2) :
    MemLp (cauchyError 1) (ENNReal.ofReal q) volume := by
  have near : MemLp (cauchyError 1) (ENNReal.ofReal q) (volume.restrict (ball (0:ℂ) 2)) :=
    (cauchy_local_memLp 0 2 q (by linarith) q2).mono
      (cauchyError_measurable 1).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa using cauchyError_bound_inv 1 one_pos z)
  have far : MemLp (cauchyError 1) (ENNReal.ofReal q) (volume.restrict (ball (0:ℂ) 2)ᶜ) := by
    apply (integrable_norm_rpow_iff (cauchyError_measurable 1).aestronglyMeasurable
      (by simp [show 0 < q by linarith]) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)]
    apply (Surface.SphereQuadratic.cubic_tail 2 (by norm_num)).mono'
      ((cauchyError_measurable 1).norm.pow_const _).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    have h : 2 ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
    have hi : (‖z‖^3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ ‖z‖))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (Real.rpow_le_rpow (norm_nonneg _) (cauchyError_one_tail z (by linarith)) (by linarith)).trans
      (Real.rpow_le_self_of_le_one (by positivity) hi hq)
  rw [← Measure.restrict_add_restrict_compl (μ := (volume : Measure ℂ)) measurableSet_ball]
  exact near.add_measure far

theorem cauchyError_scale {r : ℝ} (hr : 0 < r) (z : ℂ) :
    cauchyError (r^2) (r • z) = r⁻¹ • cauchyError 1 z := by
  have e : regDen (r^2) (r • z) = r^2 * regDen 1 z := by
    unfold regDen
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    ring
  unfold cauchyError cauchyReg
  rw [e,Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_pow]
  simp only [map_mul,Complex.conj_ofReal, mul_inv_rev]
  have h : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  by_cases hz : z = 0
  · simp [hz]
  field_simp [h,hz]
  push_cast
  ring

theorem cauchyError_moment_scale {r : ℝ} (hr : 0 < r) (q : ℝ) :
    (∫ z : ℂ, ‖cauchyError (r^2) z‖^q) =
      r^(2-q) * ∫ z : ℂ, ‖cauchyError 1 z‖^q := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z : ℂ => ‖cauchyError (r^2) z‖^q) r (hR := hr.le)
  rw [Complex.finrank_real_complex] at h
  simp only [smul_eq_mul] at h
  simp_rw [cauchyError_scale hr,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    Real.mul_rpow (by positivity : 0 ≤ r⁻¹) (norm_nonneg _),integral_const_mul,
    Real.inv_rpow hr.le] at h
  have he : r^2 ≠ 0 := pow_ne_zero _ hr.ne'
  have hp : r^q ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  rw [Real.rpow_sub hr, Real.rpow_two]
  field_simp at h ⊢
  nlinarith

end Quasiconformal.AhlforsBers
end
