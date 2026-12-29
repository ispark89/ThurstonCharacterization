/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.CZGood

@[expose] public section
/-! # The bad atoms, cancellation, and L² convergence. -/
open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal BigOperators
noncomputable section
namespace Quasiconformal.AhlforsBers
namespace CriticalCells

variable {f : ℂ → ℂ} {ℓ : ℝ} (P : CriticalCells (fun z => ‖f z‖) ℓ)

def atomFun (i : ℕ) : ℂ → ℂ := (P.cell i).indicator (f - P.goodFun)

theorem atomFun_memLp (hm : Measurable f) (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hℓ : 0 < ℓ) (i : ℕ) : MemLp (P.atomFun i) 2 volume :=
  (hf2.sub (P.goodFun_memLp hm hf hℓ)).indicator (P.measurable i).nullMeasurableSet

def atomLp (hm : Measurable f) (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hℓ : 0 < ℓ) (i : ℕ) : PlaneLp 2 :=
  (P.atomFun_memLp hm hf hf2 hℓ i).toLp (P.atomFun i)

theorem cell_subset_ball (i : ℕ) : P.cell i ⊆ ball (P.c i) (5*P.r i) := by
  rcases P.critical i with hc | he
  · exact (P.cell_subset i).trans (closedBall_subset_ball (by linarith [hc.1]))
  · simp [P.cell_empty i he]

theorem atomLp_support (hm : Measurable f) (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hℓ : 0 < ℓ) (i : ℕ) :
    ∀ᵐ z : ℂ, z ∉ ball (P.c i) (5*P.r i) → P.atomLp hm hf hf2 hℓ i z = 0 := by
  filter_upwards [(P.atomFun_memLp hm hf hf2 hℓ i).coeFn_toLp] with z hz h
  change P.atomLp hm hf hf2 hℓ i z = P.atomFun i z at hz
  rw [hz]
  exact indicator_of_notMem (fun hi => h (P.cell_subset_ball i hi)) _

theorem atomLp_zeroMean (hm : Measurable f) (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hℓ : 0 < ℓ) (i : ℕ) :
    (∫ z in ball (P.c i) (5*P.r i), P.atomLp hm hf hf2 hℓ i z) = 0 := by
  unfold atomLp
  rw [integral_congr_ae (ae_restrict_of_ae (P.atomFun_memLp hm hf hf2 hℓ i).coeFn_toLp)]
  unfold atomFun
  rw [setIntegral_indicator (P.measurable i),inter_eq_right.mpr (P.cell_subset_ball i)]
  change (∫ z in P.cell i, f z - P.goodFun z) = 0
  rw [integral_sub hf.integrableOn (P.goodFun_integrable hm hf).integrableOn]
  have e : P.goodFun =ᵐ[volume.restrict (P.cell i)] fun _ => P.average i := by
    filter_upwards [ae_restrict_mem (P.measurable i)] with z hz
    exact P.goodFun_on_cell i hz
  rw [integral_congr_ae e,P.average_integral,sub_self]

theorem atomFun_sum_in (z : ℂ) (i : ℕ) (hz : z ∈ P.cell i) (n : ℕ) :
    (∑ j ∈ Finset.range n, P.atomFun j z) =
      if i < n then f z - P.goodFun z else 0 := by
  have oth (j : ℕ) (hj : j ≠ i) : P.atomFun j z = 0 :=
    indicator_of_notMem (fun h => Set.disjoint_left.mp (P.disjoint hj) h hz) _
  by_cases hn : i < n
  · rw [ite_eq_left hn,Finset.sum_eq_single i]
    · exact indicator_of_mem hz _
    · intro j _ hj; exact oth j hj
    · simp [Finset.mem_range,hn]
  · rw [ite_eq_right hn]
    exact Finset.sum_eq_zero fun j hj => oth j (fun eq => hn (eq ▸ Finset.mem_range.mp hj))

theorem atomFun_sum_off (z : ℂ) (hz : z ∉ P.region) (n : ℕ) :
    (∑ j ∈ Finset.range n, P.atomFun j z) = 0 := by
  exact Finset.sum_eq_zero fun j _ =>
    indicator_of_notMem (fun hj => hz (mem_iUnion.mpr ⟨j,hj⟩)) _

theorem atomFun_error_bound (z : ℂ) (n : ℕ) :
    ‖(∑ j ∈ Finset.range n, P.atomFun j z) - (f z - P.goodFun z)‖^2 ≤
      ‖f z - P.goodFun z‖^2 := by
  by_cases hr : z ∈ P.region
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hr
    rw [P.atomFun_sum_in z i hi n]
    split <;> simp [norm_sub_rev]
  · rw [P.atomFun_sum_off z hr n,P.goodFun_off_region hr]
    simp

theorem atomFun_error_tendsto (z : ℂ) :
    Tendsto (fun n : ℕ => ‖(∑ j ∈ Finset.range n, P.atomFun j z) - (f z - P.goodFun z)‖^2)
      atTop (𝓝 0) := by
  by_cases hr : z ∈ P.region
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hr
    apply tendsto_atTop_of_eventually_const (i₀ := i+1)
    intro n hn
    rw [P.atomFun_sum_in z i hi n,ite_eq_left (by omega)]
    simp
  · apply tendsto_atTop_of_eventually_const (i₀ := 0)
    intro n _
    rw [P.atomFun_sum_off z hr n,P.goodFun_off_region hr]
    simp

theorem atomLp_partial_sum_tendsto (hm : Measurable f) (hf : Integrable f)
    (hf2 : MemLp f 2 volume) (hℓ : 0 < ℓ) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, P.atomLp hm hf hf2 hℓ i)
      atTop (𝓝 (hf2.toLp f - P.goodLp hm hf hℓ)) := by
  let B := hf2.toLp f - P.goodLp hm hf hℓ
  let S (n : ℕ) := ∑ i ∈ Finset.range n, P.atomLp hm hf hf2 hℓ i
  let Q (n : ℕ) (z : ℂ) := ‖(∑ j ∈ Finset.range n, P.atomFun j z) - (f z - P.goodFun z)‖^2
  have eqB : (⇑B) =ᵐ[volume] fun z => f z - P.goodFun z := by
    filter_upwards [Lp.coeFn_sub (hf2.toLp f) (P.goodLp hm hf hℓ),hf2.coeFn_toLp,
      (P.goodFun_memLp hm hf hℓ).coeFn_toLp] with z hz he hg
    change P.goodLp hm hf hℓ z = P.goodFun z at hg
    rw [hz,Pi.sub_apply,he,hg]
  have eqA : ∀ᵐ z : ℂ, ∀ i : ℕ, P.atomLp hm hf hf2 hℓ i z = P.atomFun i z :=
    ae_all_iff.mpr fun i => (P.atomFun_memLp hm hf hf2 hℓ i).coeFn_toLp
  have eqS (n : ℕ) : (⇑(S n)) =ᵐ[volume] fun z => ∑ i ∈ Finset.range n, P.atomFun i z := by
    filter_upwards [Lp.coeFn_finsetSum (Finset.range n) (fun i => P.atomLp hm hf hf2 hℓ i),eqA] with z hz he
    rw [hz,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => he i
  have es (n : ℕ) : ‖S n - B‖^2 = ∫ z, Q n z := by
    rw [planeLp_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (S n) B,eqS n,eqB] with z hz hs hb
    rw [hz,Pi.sub_apply,hs,hb]
  have measQ (n : ℕ) : Measurable (Q n) := by
    apply Measurable.pow_const
    apply Measurable.norm
    apply Measurable.sub
    · exact Finset.measurable_sum _ fun i _ =>
        (hm.sub (P.goodFun_measurable hm)).indicator (P.measurable i)
    · exact hm.sub (P.goodFun_measurable hm)
  have hfg := hf2.sub (P.goodFun_memLp hm hf hℓ)
  have hi := (memLp_two_iff_integrable_sq_norm hfg.aestronglyMeasurable).mp hfg
  have lim : Tendsto (fun n => ∫ z, Q n z) atTop (𝓝 0) := by
    simpa only [integral_zero] using (tendsto_integral_of_dominated_convergence
      (fun z => ‖f z - P.goodFun z‖^2) (fun n => (measQ n).aestronglyMeasurable) hi
      (fun n => Eventually.of_forall fun z => by
        simpa [Q,Real.norm_of_nonneg (sq_nonneg _)] using P.atomFun_error_bound z n)
      (Eventually.of_forall P.atomFun_error_tendsto))
  change Tendsto S atTop (𝓝 B)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_order.1 lim).2 (ε^2) (sq_pos_of_pos hε)] with n hn
  rw [← es n] at hn
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (S n - B)]

theorem atomLp_mass_le (hm : Measurable f) (hf : Integrable f)
    (hf2 : MemLp f 2 volume) (hℓ : 0 < ℓ) :
    (∑' i, ENNReal.ofReal (atomL1 (P.c i) (5*P.r i) (P.atomLp hm hf hf2 hℓ i))) ≤
      2 * ∫⁻ z, ‖f z‖ₑ := by
  have eq (i : ℕ) :
      ENNReal.ofReal (atomL1 (P.c i) (5*P.r i) (P.atomLp hm hf hf2 hℓ i)) =
        ∫⁻ z in P.cell i, ‖f z - P.goodFun z‖ₑ := by
    have : IsFiniteMeasure ((volume : Measure ℂ).restrict (ball (P.c i) (5*P.r i))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hi := ((Lp.memLp (P.atomLp hm hf hf2 hℓ i)).restrict
      (ball (P.c i) (5*P.r i))).integrable (by norm_num)
    unfold atomL1 atomLp
    unfold atomLp at hi
    rw [ofReal_integral_norm_eq_lintegral_eNorm hi]
    rw [lintegral_congr_ae ((ae_restrict_of_ae (P.atomFun_memLp hm hf hf2 hℓ i).coeFn_toLp).mono
      fun z hz => congrArg ENorm.eNorm hz)]
    have e (z : ℂ) : ‖P.atomFun i z‖ₑ = (P.cell i).indicator (fun x => ‖f x - P.goodFun x‖ₑ) z := by
      by_cases hz : z ∈ P.cell i <;> simp [atomFun,hz]
    simp_rw [e]
    rw [lintegral_indicator (P.measurable i),Measure.restrict_restrict (P.measurable i),
      inter_eq_left.mpr (P.cell_subset_ball i)]
  simp_rw [eq]
  rw [← lintegral_iUnion P.measurable P.disjoint]
  calc
    _ ≤ ∫⁻ z, ‖f z - P.goodFun z‖ₑ := by
      simpa only [Measure.restrict_univ] using
        lintegral_mono_set (f := fun z => ‖f z - P.goodFun z‖ₑ) (subset_univ (⋃ i, P.cell i))
    _ ≤ ∫⁻ z, ‖f z‖ₑ + ‖P.goodFun z‖ₑ := lintegral_mono fun _ => eNorm_sub_le
    _ = (∫⁻ z, ‖f z‖ₑ) + ∫⁻ z, ‖P.goodFun z‖ₑ := lintegral_add_left hm.eNorm _
    _ ≤ (∫⁻ z, ‖f z‖ₑ) + ∫⁻ z, ‖f z‖ₑ := add_le_add (le_refl _) (P.goodFun_mass_le hf)
    _ = _ := (two_mul _).symm

end CriticalCells
end Quasiconformal.AhlforsBers
end
