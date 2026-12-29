/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.WeakType

@[expose] public section
/-! # Truncation distribution estimate for Marcinkiewicz interpolation. -/
open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

def highSet (F : PlaneLp 2) (t : ℝ) : Set ℂ := {z | t ≤ ‖F z‖}

theorem highSet_measurable (F : PlaneLp 2) (t : ℝ) : MeasurableSet (highSet F t) :=
  measurableSet_le measurable_const (Lp.stronglyMeasurable F).measurable.norm

def lowTrunc (F : PlaneLp 2) (t : ℝ) : PlaneLp 2 :=
  ((Lp.memLp F).indicator (highSet_measurable F t).compl.nullMeasurableSet).toLp
    ((highSet F t)ᶜ.indicator F)

def highTrunc (F : PlaneLp 2) (t : ℝ) : PlaneLp 2 :=
  ((Lp.memLp F).indicator (highSet_measurable F t).nullMeasurableSet).toLp
    ((highSet F t).indicator F)

theorem lowTrunc_ae (F : PlaneLp 2) (t : ℝ) :
    (⇑(lowTrunc F t)) =ᵐ[volume] (highSet F t)ᶜ.indicator F :=
  MemLp.coeFn_toLp _

theorem highTrunc_ae (F : PlaneLp 2) (t : ℝ) :
    (⇑(highTrunc F t)) =ᵐ[volume] (highSet F t).indicator F :=
  MemLp.coeFn_toLp _

theorem trunc_sum (F : PlaneLp 2) (t : ℝ) : lowTrunc F t + highTrunc F t = F := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (lowTrunc F t) (highTrunc F t),lowTrunc_ae F t,highTrunc_ae F t] with z h e₁ e₂
  rw [h,Pi.add_apply,e₁,e₂]
  by_cases hz : z ∈ highSet F t <;> simp [hz]

theorem highTrunc_integrable (F : PlaneLp 2) {t : ℝ} (ht : 0 < t) :
    Integrable (highTrunc F t) := by
  have hf := Lp.memLp F
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  refine (hi.const_mul t⁻¹).mono' (Lp.stronglyMeasurable _).aestronglyMeasurable ?_
  filter_upwards [highTrunc_ae F t] with z hz
  rw [hz]
  by_cases h : z ∈ highSet F t
  · rw [indicator_of_mem h,← div_eq_inv_mul]
    have hp : t ≤ ‖F z‖ := h
    apply (le_div_iff₀ ht).mpr
    nlinarith [mul_nonneg (norm_nonneg (F z)) (sub_nonneg.mpr hp)]
  · rw [indicator_of_notMem h,norm_zero]
    positivity

theorem highTrunc_mass (F : PlaneLp 2) (t : ℝ) :
    (∫ z, ‖highTrunc F t z‖) = ∫ z in highSet F t, ‖F z‖ := by
  rw [integral_congr_ae ((highTrunc_ae F t).mono fun z hz => congrArg norm hz),← integral_indicator (highSet_measurable F t)]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ highSet F t <;> simp [hz]

theorem lowTrunc_energy (F : PlaneLp 2) (t : ℝ) :
    ‖lowTrunc F t‖^2 = ∫ z in (highSet F t)ᶜ, ‖F z‖^2 := by
  rw [planeLp_norm_sq_integral,
    integral_congr_ae ((lowTrunc_ae F t).mono fun z hz => by rw [hz]),
    ← integral_indicator (highSet_measurable F t).compl]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ highSet F t <;> simp [hz]

theorem beurling_add_level_bound (g b : PlaneLp 2) {e : ℝ≥0∞} :
    (volume : Measure ℂ) {z | e+e ≤ ‖beurlingL2 (g+b) z‖ₑ} ≤
      volume {z | e ≤ ‖beurlingL2 g z‖ₑ} + volume {z | e ≤ ‖beurlingL2 b z‖ₑ} := by
  have cov : ∀ᵐ z : ℂ, z ∈ {z | e+e ≤ ‖beurlingL2 (g+b) z‖ₑ} →
      z ∈ {z | e ≤ ‖beurlingL2 g z‖ₑ} ∪ {z | e ≤ ‖beurlingL2 b z‖ₑ} := by
    filter_upwards [Lp.coeFn_add (beurlingL2 g) (beurlingL2 b)] with z hz h
    change e+e ≤ ‖beurlingL2 (g+b) z‖ₑ at h
    rw [map_add,hz,Pi.add_apply] at h
    by_cases hg : e ≤ ‖beurlingL2 g z‖ₑ
    · exact Or.inl hg
    by_cases hb : e ≤ ‖beurlingL2 b z‖ₑ
    · exact Or.inr hb
    exact False.elim ((not_lt_of_ge h) ((eNorm_add_le _ _).trans_lt
      (ENNReal.add_lt_add (lt_of_not_ge hg) (lt_of_not_ge hb))))
  exact (measure_mono_ae cov).trans (measure_union_le _ _)

/-- Split at the evaluation threshold. This is the integrand estimate
in the layer-cake proof of strong (p,p), 1 < p < 2. -/
theorem beurling_truncation_bound (F : PlaneLp 2) {t : ℝ} (ht : 0 < t) :
    (volume : Measure ℂ) {z | ENNReal.ofReal t+ENNReal.ofReal t ≤ ‖beurlingL2 F z‖ₑ} ≤
      ENNReal.ofReal (∫ z in (highSet F t)ᶜ, ‖F z‖^2)/ENNReal.ofReal t^2 +
      ENNReal.ofReal weakTypeConstant * (∫⁻ z in highSet F t, ‖F z‖ₑ)/ENNReal.ofReal t := by
  have g := beurling_good_level_bound (lowTrunc F t)
    (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  rw [lowTrunc_energy] at g
  have b := beurling_weakType (highTrunc F t) (highTrunc_integrable F ht) ht
  have hhi := highTrunc_integrable F ht
  have hh : (∫⁻ z in highSet F t, ‖F z‖ₑ) = ENNReal.ofReal (∫ z, ‖highTrunc F t z‖) := by
    rw [highTrunc_mass F t]
    have h_int : IntegrableOn F (highSet F t) := by
      have h_ind : Integrable ((highSet F t).indicator F) :=
        hhi.congr (highTrunc_ae F t)
      exact (integrable_indicator_iff (highSet_measurable F t)).mp h_ind
    exact (ofReal_integral_norm_eq_lintegral_eNorm h_int).symm
  rw [ENNReal.ofReal_div_of_pos ht,ENNReal.ofReal_mul weakTypeConstant_nonneg,← hh] at b
  calc
    _ ≤ _ := by
      nth_rw 1 [← trunc_sum F t]
      exact beurling_add_level_bound (lowTrunc F t) (highTrunc F t)
    _ ≤ _ := add_le_add g b

end Quasiconformal.AhlforsBers
end
