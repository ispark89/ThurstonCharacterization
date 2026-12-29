/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.CauchyLp
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
/-! # The Calderón–Zygmund kernel of the planar Beurling transform

We use the unscaled kernel (z^{-2}); the factor (-1/\pi) in the
Beurling convention does not affect the shape estimates. -/
open MeasureTheory Set Metric Filter Complex
noncomputable section
namespace Quasiconformal.AhlforsBers

def beurlingKernel (z : ℂ) : ℂ := (z ^ 2)⁻¹

theorem beurlingKernel_measurable : Measurable beurlingKernel := by
  unfold beurlingKernel
  fun_prop

theorem beurlingKernel_norm (z : ℂ) :
    ‖beurlingKernel z‖ = (‖z‖ ^ 2)⁻¹ := by
  simp [beurlingKernel, norm_inv, norm_pow]

theorem beurlingKernel_rotate (z : ℂ) :
    beurlingKernel (I * z) = -beurlingKernel z := by
  unfold beurlingKernel
  rw [mul_pow, I_sq, neg_one_mul, inv_neg]

theorem beurlingKernel_scale (a : ℝ) (z : ℂ) :
    beurlingKernel ((a : ℂ) * z) = ((a : ℂ) ^ 2)⁻¹ * beurlingKernel z := by
  simp [beurlingKernel, mul_pow, mul_inv_rev, mul_comm]

/-- The pointwise CZ smoothness estimate, with an explicit constant. -/
theorem beurlingKernel_sub_le (z w : ℂ) (nz : z ≠ 0)
    (near : 2 * ‖z-w‖ ≤ ‖z‖) :
    ‖beurlingKernel z - beurlingKernel w‖ ≤ 10 * ‖z-w‖ / ‖z‖^3 := by
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr nz
  have h1 : ‖z‖ / 2 ≤ ‖w‖ := by linarith [norm_sub_norm_le z w]
  have h2 : ‖w‖ ≤ 3 * ‖z‖ / 2 := by
    rw [norm_sub_rev] at near
    linarith [norm_sub_norm_le w z]
  have hw : 0 < ‖w‖ := by linarith
  have nw : w ≠ 0 := norm_pos_iff.mp hw
  have e : beurlingKernel z - beurlingKernel w = (w-z)*(w+z)/(z^2*w^2) := by
    unfold beurlingKernel
    field_simp
    ring
  rw [e,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,norm_sub_rev w z]
  have h3 : ‖w+z‖ ≤ 5*‖z‖/2 := (norm_add_le _ _).trans (by linarith)
  have h4 : ‖z‖^2 / 4 ≤ ‖w‖^2 := by
    nlinarith [sq_nonneg (‖w‖-‖z‖/2), mul_nonneg (sub_nonneg.mpr h1) (by positivity : 0 ≤ ‖z‖)]
  calc
    _ ≤ (‖z-w‖ * (5 * ‖z‖ / 2)) / (‖z‖^2 * (‖z‖^2/4)) := by
      apply div_le_div₀
      · positivity
      · gcongr
      · positivity
      · gcongr
    _ = 10 * ‖z-w‖ / ‖z‖^3 := by field_simp; ring

/-- The truncated annulus kernel is integrable, since the inner radius is positive. -/
theorem beurlingKernel_annulus_integrable (r R : ℝ) (hr : 0 < r) :
    IntegrableOn beurlingKernel (ball (0:ℂ) R \ ball 0 r) := by
  let s := ball (0:ℂ) R \ ball 0 r
  have ms : MeasurableSet s := measurableSet_ball.diff measurableSet_ball
  have fin : volume s < ⊤ :=
    (measure_mono sdiff_subset).trans_lt (measure_ball_lt_top (μ := volume))
  have b : ∀ᵐ z ∂volume.restrict s, ‖beurlingKernel z‖ ≤ (r^2)⁻¹ := by
    filter_upwards [ae_restrict_mem ms] with z hz
    rw [beurlingKernel_norm]
    have h : r ≤ ‖z‖ := by simpa [s, mem_ball_zero_iff,not_lt] using hz.2
    exact inv_anti₀ (by positivity) (by gcongr)
  let : IsFiniteMeasure (volume.restrict s) := ⟨by simpa [Measure.restrict_apply_univ] using fin⟩
  exact Integrable.mono' (integrable_const ((r^2)⁻¹)) beurlingKernel_measurable.aestronglyMeasurable b

/-- Cancellation on concentric annuli. Quarter-turn invariance of
Lebesgue measure avoids evaluating the singular angular integral. -/
theorem beurlingKernel_annulus_cancel (r R : ℝ) :
    (∫ z in ball (0:ℂ) R \ ball 0 r, beurlingKernel z) = 0 := by
  let s := ball (0:ℂ) R \ ball 0 r
  let a : Circle := ⟨I, by exact mem_sphere_zero_iff_norm.mpr norm_I⟩
  let rot := rotation a
  have ea (z : ℂ) : rot z = I*z := by exact rotation_apply a z
  have eq (z : ℂ) : s.indicator beurlingKernel (rot z) = -s.indicator beurlingKernel z := by
    have m : rot z ∈ s ↔ z ∈ s := by simp [s, rot.norm_map]
    by_cases h : z ∈ s
    · rw [indicator_of_mem h,indicator_of_mem (m.mpr h),ea,beurlingKernel_rotate]
    · rw [indicator_of_notMem h,indicator_of_notMem (not_congr m |>.mpr h),neg_zero]
  rw [← integral_indicator (measurableSet_ball.diff measurableSet_ball)]
  change ∫ z, s.indicator beurlingKernel z = 0
  have e := rot.measurePreserving.integral_comp
      rot.toHomeomorph.measurableEmbedding (s.indicator beurlingKernel)
  have e' : (∫ z, s.indicator beurlingKernel z) = -(∫ z, s.indicator beurlingKernel z) := by
    calc
      _ = ∫ z, s.indicator beurlingKernel (rot z) := e.symm
      _ = ∫ z, -s.indicator beurlingKernel z := integral_congr_ae (Eventually.of_forall eq)
      _ = _ := integral_neg _
  linear_combination (1/2:ℂ) * e'

end Quasiconformal.AhlforsBers
end
