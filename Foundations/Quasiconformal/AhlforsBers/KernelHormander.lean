/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.BeurlingKernel
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
/-! # Integral Hörmander bound for the Beurling kernel

The bound is uniform in the displacement, by the homogeneity of
the cubic majorant in two real dimensions. -/
open MeasureTheory Set Metric Filter
noncomputable section
namespace Quasiconformal.AhlforsBers

def tailWeight (r : ℝ) : ℂ → ℝ :=
  (ball (0:ℂ) (2*r))ᶜ.indicator (fun z => (‖z‖ ^ 3)⁻¹)

theorem tailWeight_one_integrable : Integrable (tailWeight 1) := by
  unfold tailWeight
  apply (integrable_indicator_iff measurableSet_ball.compl).mpr
  exact Surface.SphereQuadratic.cubic_tail _ (by norm_num)

theorem tailWeight_dilate (r : ℝ) (hr : 0 < r) (z : ℂ) :
    tailWeight r (r • z) = (r^3)⁻¹ * tailWeight 1 z := by
  have m : r • z ∈ (ball (0:ℂ) (2*r))ᶜ ↔ z ∈ (ball (0:ℂ) (2*1))ᶜ := by
    simp only [mem_compl_iff,mem_ball_zero_iff,not_lt,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,mul_one]
    rw [mul_comm (2:ℝ) r,mul_le_mul_iff_right₀ hr]
  unfold tailWeight
  by_cases hz : z ∈ (ball (0:ℂ) (2*1))ᶜ
  · rw [indicator_of_mem hz,indicator_of_mem (m.mpr hz),norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,mul_pow,mul_inv_rev]
    ring
  · rw [indicator_of_notMem hz,indicator_of_notMem ((not_congr m).mpr hz),mul_zero]

theorem tailWeight_integrable (r : ℝ) (hr : 0 < r) : Integrable (tailWeight r) := by
  apply (integrable_comp_smul_iff volume _ hr.ne').mp
  exact (tailWeight_one_integrable.const_mul ((r^3)⁻¹)).congr
    (Eventually.of_forall fun z => (tailWeight_dilate r hr z).symm)

theorem tailWeight_integral (r : ℝ) (hr : 0 < r) :
    r * (∫ z, tailWeight r z) = ∫ z, tailWeight 1 z := by
  have a := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) (tailWeight r) r (hR := hr.le)
  rw [Complex.finrank_real_complex,smul_eq_mul] at a
  simp_rw [tailWeight_dilate r hr,integral_const_mul] at a
  have ne : r ≠ 0 := hr.ne'
  field_simp at a
  nlinarith

/-- Absolute integrability of the translated kernel difference off the
ball of radius twice the displacement; the usual CZ Hörmander region. -/
theorem kernelDifference_integrable (h : ℂ) :
    IntegrableOn (fun z => ‖beurlingKernel z - beurlingKernel (z-h)‖)
      (ball (0:ℂ) (2*‖h‖))ᶜ := by
  by_cases hh : h = 0
  · simp [hh]
  have hr : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have i : IntegrableOn (fun z : ℂ => 10*‖h‖ * (‖z‖^3)⁻¹)
      (ball (0:ℂ) (2*‖h‖))ᶜ := by
    apply Integrable.const_mul
    exact (integrable_indicator_iff measurableSet_ball.compl).mp (tailWeight_integrable _ hr)
  apply i.mono' (by
    exact ((beurlingKernel_measurable.sub (beurlingKernel_measurable.comp (measurable_id.sub measurable_const))).norm).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
  have le : 2*‖h‖ ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
  have nz : z ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  simpa [div_eq_mul_inv] using beurlingKernel_sub_le z (z-h) nz (by simpa using le)

/-- Uniform integral Hörmander estimate with a finite explicit constant. -/
theorem kernelDifference_integral_le (h : ℂ) :
    (∫ z in (ball (0:ℂ) (2*‖h‖))ᶜ,
      ‖beurlingKernel z - beurlingKernel (z-h)‖) ≤ 10 * (∫ z, tailWeight 1 z) := by
  by_cases hh : h = 0
  · simp only [hh,sub_zero,sub_self,norm_zero,integral_zero]
    apply mul_nonneg (by norm_num)
    apply integral_nonneg
    intro z
    unfold tailWeight
    apply indicator_nonneg
    intro z _
    positivity
  have hr : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have i : IntegrableOn (fun z : ℂ => 10*‖h‖ * (‖z‖^3)⁻¹)
      (ball (0:ℂ) (2*‖h‖))ᶜ := by
    apply Integrable.const_mul
    exact (integrable_indicator_iff measurableSet_ball.compl).mp (tailWeight_integrable _ hr)
  calc
    _ ≤ ∫ z in (ball (0:ℂ) (2*‖h‖))ᶜ, 10*‖h‖*(‖z‖^3)⁻¹ := by
      apply integral_mono_ae (kernelDifference_integrable h) i
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
      have le : 2*‖h‖ ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
      have nz : z ≠ 0 := norm_pos_iff.mp (by linarith)
      simpa [div_eq_mul_inv] using beurlingKernel_sub_le z (z-h) nz (by simpa using le)
    _ = 10 * (∫ z, tailWeight 1 z) := by
      rw [integral_const_mul,← integral_indicator measurableSet_ball.compl]
      change 10*‖h‖*(∫ z, tailWeight ‖h‖ z) = _
      rw [mul_assoc,tailWeight_integral _ hr]

end Quasiconformal.AhlforsBers
end
