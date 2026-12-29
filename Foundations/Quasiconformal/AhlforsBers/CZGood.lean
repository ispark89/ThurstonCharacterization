/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.CriticalCells

@[expose] public section
/-! # Calderón–Zygmund good part on the disjoint critical cells. -/
open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers
namespace CriticalCells

variable {f : ℂ → ℂ} {ℓ : ℝ} (P : CriticalCells (fun z => ‖f z‖) ℓ)

def region : Set ℂ := ⋃ i, P.cell i

theorem region_measurable : MeasurableSet P.region := MeasurableSet.iUnion P.measurable

def average (i : ℕ) : ℂ := (volume.real (P.cell i))⁻¹ • ∫ z in P.cell i, f z

def goodFun (z : ℂ) : ℂ :=
  (P.regionᶜ).indicator f z + ∑' i, (P.cell i).indicator (fun _ => P.average i) z

theorem goodFun_on_cell (i : ℕ) {z : ℂ} (hz : z ∈ P.cell i) :
    P.goodFun z = P.average i := by
  have hu : z ∈ P.region := mem_iUnion.mpr ⟨i,hz⟩
  have nou (j : ℕ) (ne : j ≠ i) : z ∉ P.cell j := fun hj =>
    Set.disjoint_left.mp (P.disjoint ne) hj hz
  unfold goodFun
  rw [indicator_of_notMem (by simpa only [mem_compl_iff,not_not] using hu),
    zero_add,tsum_eq_single i]
  · exact indicator_of_mem hz _
  · intro j hj
    exact indicator_of_notMem (nou j hj) _

theorem goodFun_off_region {z : ℂ} (hz : z ∉ P.region) : P.goodFun z = f z := by
  unfold goodFun
  rw [indicator_of_mem (mem_compl hz)]
  have e (i : ℕ) : (P.cell i).indicator (fun _ => P.average i) z = 0 :=
    indicator_of_notMem (fun hi => hz (mem_iUnion.mpr ⟨i,hi⟩)) _
  simp [e]

theorem goodFun_measurable (hf : Measurable f) : Measurable P.goodFun := by
  exact (hf.indicator P.region_measurable.compl).add
    (Measurable.tsum fun i => measurable_const.indicator (P.measurable i))

theorem average_norm_mul_le (i : ℕ) :
    volume.real (P.cell i) * ‖P.average i‖ ≤ ∫ z in P.cell i, ‖f z‖ := by
  have vnon : 0 ≤ volume.real (P.cell i) := by positivity
  rcases P.critical i with hc | he
  · have vp := P.cell_real_pos i hc.1
    unfold average
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr vnon),← mul_assoc,mul_inv_cancel₀ vp.ne',one_mul]
    exact norm_integral_le_integral_norm _
  · simp [P.cell_empty i he]

theorem average_norm_le (hf : Integrable f) (hℓ : 0 < ℓ) (i : ℕ) :
    ‖P.average i‖ ≤ 16*ℓ := by
  rcases P.critical i with hc | he
  · have vp := P.cell_real_pos i hc.1
    have b := (P.average_norm_mul_le i).trans (P.cell_average_bound (fun _ => norm_nonneg _) hf.norm hℓ i)
    by_contra! h
    have po := mul_pos vp (sub_pos.mpr h)
    linarith [b,show volume.real (P.cell i) * (‖P.average i‖ - 16*ℓ) =
      volume.real (P.cell i) * ‖P.average i‖ - (16*ℓ)*volume.real (P.cell i) by ring]
  · simp [average,P.cell_empty i he]
    positivity

theorem goodFun_norm_le (hf : Integrable f) (hℓ : 0 < ℓ) :
    ∀ᵐ z : ℂ, ‖P.goodFun z‖ ≤ 16*ℓ := by
  filter_upwards [P.high_cover] with z hz
  by_cases he : z ∈ P.region
  · obtain ⟨i,hi⟩ := mem_iUnion.mp he
    rw [P.goodFun_on_cell i hi]
    exact P.average_norm_le hf hℓ i
  · rw [P.goodFun_off_region he]
    have hlt : ‖f z‖ ≤ ℓ := le_of_not_gt (fun h => he (hz h))
    linarith

theorem average_integral (i : ℕ) :
    (∫ _z in P.cell i, P.average i) = ∫ z in P.cell i, f z := by
  rcases P.critical i with hc | he
  · rw [setIntegral_const,average,smul_smul,mul_inv_cancel₀ (P.cell_real_pos i hc.1).ne',one_smul]
  · simp [P.cell_empty i he]

theorem goodFun_cell_mass_le (hf : Integrable f) (i : ℕ) :
    (∫⁻ z in P.cell i, ‖P.goodFun z‖ₑ) ≤ ∫⁻ z in P.cell i, ‖f z‖ₑ := by
  have e : P.goodFun =ᵐ[volume.restrict (P.cell i)] fun _ => P.average i := by
    filter_upwards [ae_restrict_mem (P.measurable i)] with z hz
    exact P.goodFun_on_cell i hz
  rw [lintegral_congr_ae (e.mono fun z hz => congrArg ENorm.eNorm hz)]
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict (P.cell i)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (P.cell_finite i).lt_top⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_const (P.average i)),
    ← ofReal_integral_norm_eq_lintegral_eNorm hf.integrableOn,setIntegral_const,smul_eq_mul]
  exact ENNReal.ofReal_le_ofReal (P.average_norm_mul_le i)

theorem goodFun_mass_le (hf : Integrable f) :
    (∫⁻ z, ‖P.goodFun z‖ₑ) ≤ ∫⁻ z, ‖f z‖ₑ := by
  have e : P.goodFun =ᵐ[volume.restrict P.regionᶜ] f := by
    filter_upwards [ae_restrict_mem P.region_measurable.compl] with z hz
    exact P.goodFun_off_region hz
  have on : (∫⁻ z in P.region, ‖P.goodFun z‖ₑ) ≤ ∫⁻ z in P.region, ‖f z‖ₑ := by
    unfold region
    rw [lintegral_iUnion P.measurable P.disjoint,lintegral_iUnion P.measurable P.disjoint]
    exact tsum_le_tsum (P.goodFun_cell_mass_le hf)
  calc
    _ = (∫⁻ z in P.region, ‖P.goodFun z‖ₑ) + ∫⁻ z in P.regionᶜ, ‖P.goodFun z‖ₑ := by
      rw [← lintegral_add_measure,Measure.restrict_add_restrict_compl P.region_measurable]
    _ ≤ (∫⁻ z in P.region, ‖f z‖ₑ) + ∫⁻ z in P.regionᶜ, ‖f z‖ₑ := by
      rw [lintegral_congr_ae (e.mono fun z hz => congrArg ENorm.eNorm hz)]
      gcongr
    _ = _ := by rw [← lintegral_add_measure,Measure.restrict_add_restrict_compl P.region_measurable]

theorem goodFun_integrable (hm : Measurable f) (hf : Integrable f) :
    Integrable P.goodFun := by
  refine ⟨(P.goodFun_measurable hm).aestronglyMeasurable,?_⟩
  exact (P.goodFun_mass_le hf).trans_lt hf.hasFiniteIntegral

theorem goodFun_memLp (hm : Measurable f) (hf : Integrable f) (hℓ : 0 < ℓ) :
    MemLp P.goodFun 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (P.goodFun_measurable hm).aestronglyMeasurable).mpr
  have hi := ((P.goodFun_integrable hm hf).norm.const_mul (16*ℓ))
  refine hi.mono' ((P.goodFun_measurable hm).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [P.goodFun_norm_le hf hℓ] with z hz
  have nn : 0 ≤ ‖P.goodFun z‖ := norm_nonneg _
  simpa [Real.norm_of_nonneg (sq_nonneg ‖P.goodFun z‖)] using
    (show ‖P.goodFun z‖^2 ≤ 16*ℓ * ‖P.goodFun z‖ by nlinarith)

def goodLp (hm : Measurable f) (hf : Integrable f) (hℓ : 0 < ℓ) : PlaneLp 2 :=
  (P.goodFun_memLp hm hf hℓ).toLp P.goodFun

theorem goodLp_energy (hm : Measurable f) (hf : Integrable f) (hℓ : 0 < ℓ) :
    ‖P.goodLp hm hf hℓ‖^2 ≤ (16*ℓ) * ∫ z, ‖f z‖ := by
  rw [planeLp_norm_sq_integral]
  have e : (⇑(P.goodLp hm hf hℓ)) =ᵐ[volume] P.goodFun := (P.goodFun_memLp hm hf hℓ).coeFn_toLp
  rw [integral_congr_ae (e.mono fun z hz => by rw [hz])]
  have gi := P.goodFun_integrable hm hf
  have ms := P.goodFun_memLp hm hf hℓ
  have mass : (∫ z, ‖P.goodFun z‖) ≤ ∫ z, ‖f z‖ := by
    have b := P.goodFun_mass_le hf
    rw [← ofReal_integral_norm_eq_lintegral_eNorm gi,← ofReal_integral_norm_eq_lintegral_eNorm hf] at b
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)).mp b
  calc
    _ ≤ ∫ z, (16*ℓ)*‖P.goodFun z‖ := by
      apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm ms.aestronglyMeasurable).mp ms)
        (gi.norm.const_mul _)
      filter_upwards [P.goodFun_norm_le hf hℓ] with z hz
      nlinarith [norm_nonneg (P.goodFun z)]
    _ = (16*ℓ) * ∫ z, ‖P.goodFun z‖ := integral_const_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (by positivity)

end CriticalCells
end Quasiconformal.AhlforsBers
end
