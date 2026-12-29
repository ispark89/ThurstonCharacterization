/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.BeurlingKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
/-! # Principal value on locally Lipschitz integrable input

Cancellation converts the principal value to an absolutely integrable
subtracted kernel. The estimate is at the origin in translated
coordinates; shifting the input gives the corresponding statement at
any evaluation point. No assertion of Lᵖ boundedness is made here. -/
open MeasureTheory Set Metric Filter Topology
noncomputable section
namespace Quasiconformal.AhlforsBers

def regularizedKernel (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  beurlingKernel z * (f z - (ball (0:ℂ) 1).indicator (fun _ => f 0) z)

theorem regularizedKernel_measurable (f : ℂ → ℂ) (hf : Measurable f) :
    Measurable (regularizedKernel f) :=
  beurlingKernel_measurable.mul (hf.sub (measurable_const.indicator measurableSet_ball))

/-- Local Lipschitz cancellation is enough to gain one integrable power. -/
theorem regularizedKernel_integrable (f : ℂ → ℂ) (hf : Measurable f) (hi : Integrable f)
    {L : ℝ} (lip : ∀ z ∈ ball (0:ℂ) 1, ‖f z - f 0‖ ≤ L*‖z‖) :
    Integrable (regularizedKernel f) := by
  have nearI : IntegrableOn (regularizedKernel f) (ball (0:ℂ) 1) := by
    have h : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (ball (0:ℂ) 1) := by
      change Integrable _ (volume.restrict (ball (0:ℂ) 1))
      simpa [norm_inv] using (Surface.SphereQuadratic.cauchy_local 0 1).norm
    apply (h.const_mul L).mono' (regularizedKernel_measurable f hf).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with z hz
    rw [regularizedKernel,indicator_of_mem hz,norm_mul,beurlingKernel_norm]
    by_cases h0 : z = 0
    · simp [h0]
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr h0
      calc
        _ ≤ (‖z‖^2)⁻¹*(L*‖z‖) := mul_le_mul_of_nonneg_left (lip z hz) (by positivity)
        _ = L*‖z‖⁻¹ := by field_simp
  have far : IntegrableOn (regularizedKernel f) (ball (0:ℂ) 1)ᶜ := by
    apply (hi.integrableOn.norm).mono' (regularizedKernel_measurable f hf).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball.compl] with z hz
    have h : 1 ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
    rw [regularizedKernel,indicator_of_notMem hz,sub_zero,norm_mul,beurlingKernel_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ h))
  rw [← Measure.restrict_add_restrict_compl (μ := (volume : Measure ℂ)) (s := ball (0:ℂ) 1) measurableSet_ball]
  exact Integrable.add_measure nearI far

/-- The ordinary truncated kernel and the truncated regularized kernel
have equal integrals, by cancellation on the truncated unit disk. -/
theorem truncatedKernel_eq_regularized (f : ℂ → ℂ)
    (hi : Integrable (regularizedKernel f)) (ε : ℝ) (hε : 0 < ε) :
    (∫ z in (ball (0:ℂ) ε)ᶜ, beurlingKernel z * f z) =
      ∫ z in (ball (0:ℂ) ε)ᶜ, regularizedKernel f z := by
  let s := (ball (0:ℂ) ε)ᶜ
  let A := ball (0:ℂ) 1
  let g : ℂ → ℂ := A.indicator (fun z => beurlingKernel z * f 0)
  have ig : IntegrableOn g s := by
    apply (integrableOn_indicator_iff measurableSet_ball.nullMeasurableSet).mpr
    change IntegrableOn _ (ball (0:ℂ) 1 \ ball 0 ε)
    exact (beurlingKernel_annulus_integrable ε 1 hε).mul_const _
  have eq : (fun z => beurlingKernel z * f z) = fun z => regularizedKernel f z + g z := by
    funext z
    by_cases h : z ∈ A
    · simp [regularizedKernel,g,A,h]
      ring
    · simp [regularizedKernel,g,A,h]
  rw [eq,integral_add hi.integrableOn ig]
  have zero : (∫ z in s, g z) = 0 := by
    unfold g
    rw [setIntegral_indicator measurableSet_ball]
    rw [inter_comm]
    change (∫ z in ball (0:ℂ) 1 \ ball 0 ε, beurlingKernel z*f 0) = 0
    rw [integral_mul_const,beurlingKernel_annulus_cancel,zero_mul]
  rw [zero,add_zero]

/-- The singular integral has an actual Cauchy principal limit for
integrable, measurable input that is Lipschitz at the evaluation point. -/
theorem principalValue_exists (f : ℂ → ℂ) (hf : Measurable f) (hi : Integrable f)
    {L : ℝ} (lip : ∀ z ∈ ball (0:ℂ) 1, ‖f z-f 0‖ ≤ L*‖z‖) :
    Tendsto (fun ε : ℝ => ∫ z in (ball (0:ℂ) ε)ᶜ, beurlingKernel z*f z)
      (𝓝[>] 0) (𝓝 (∫ z, regularizedKernel f z)) := by
  have int := regularizedKernel_integrable f hf hi lip
  let F (ε : ℝ) := (ball (0:ℂ) ε)ᶜ.indicator (regularizedKernel f)
  have lim : Tendsto (fun ε : ℝ => ∫ z, F ε z) (𝓝[>] 0)
      (𝓝 (∫ z, regularizedKernel f z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖regularizedKernel f z‖)
    · exact Eventually.of_forall fun ε =>
        (regularizedKernel_measurable f hf |>.indicator measurableSet_ball.compl).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun z => by
        unfold F
        by_cases h : z ∈ (ball (0:ℂ) ε)ᶜ <;> simp [h]
    · exact int.norm
    · filter_upwards [(volume : Measure ℂ).ae_ne (0:ℂ)] with z nz
      have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < ‖z‖ :=
        (gt_mem_nhds (norm_pos_iff.mpr nz)).filter_mono nhdsWithin_le_nhds
      apply tendsto_const_nhds.congr'
      filter_upwards [ev] with ε hε
      unfold F
      rw [indicator_of_mem]
      exact fun h => (not_lt_of_ge hε.le) (mem_ball_zero_iff.mp h)
  apply lim.congr'
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [ev] with ε he
  change (∫ z, (ball (0:ℂ) ε)ᶜ.indicator (regularizedKernel f) z) = _
  rw [integral_indicator measurableSet_ball.compl,truncatedKernel_eq_regularized f int ε he]

end Quasiconformal.AhlforsBers
end
