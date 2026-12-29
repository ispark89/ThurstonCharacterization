/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.Difference
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! # Weak limits of square-integrable difference quotients

Use Fatou's lemma for the limiting energy and dominated convergence after
subtracting a small multiple of the varying energy from the pairing error.
-/
open MeasureTheory Topology Filter
open scoped ENNReal
noncomputable section
namespace Surface.Weyl

variable {μ : Measure ℂ} {u : ℕ → ℂ → ℂ} {v : ℂ → ℂ} {C : ℝ}

theorem square_iff {h : ℂ → ℂ} (m : AEStronglyMeasurable h μ) :
    MemLp h 2 μ ↔ Integrable (fun x => ‖h x‖ ^ 2) μ := by
  rw [← memLp_one_iff_integrable]
  convert! (memLp_norm_rpow_iff m two_ne_zero ENNReal.ofNat_ne_top).symm
  · simp
  · rw [div_eq_mul_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

private theorem energy_limit (meas : ∀ n, AEStronglyMeasurable (u n) μ)
    (lim : ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (bd : ∀ᶠ n in atTop, MemLp (u n) 2 μ ∧ (∫ z, ‖u n z‖ ^ 2 ∂μ) ≤ C) :
    MemLp v 2 μ := by
  have mv := aestronglyMeasurable_of_tendsto_ae atTop meas lim
  apply (square_iff mv).mpr
  refine ⟨mv.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)]
  let f (n : ℕ) (z : ℂ) := ENNReal.ofReal (‖u n z‖ ^ 2)
  have fm : ∀ n, AEMeasurable (f n) μ :=
    fun n => ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((meas n).norm.pow 2).aemeasurable
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) fm).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [lim] with z hz
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hz.norm.pow 2)).liminf_eq.symm.le)
  · refine liminf_le_of_le (h := ?_)
    intro b hb
    obtain ⟨n,⟨hu,hc⟩,h⟩ := (bd.and hb).exists
    apply h.trans
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal ((square_iff (meas n)).mp hu)
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hc

private theorem excess_bound {δ : ℝ} (hδ : 0 < δ) (a b c : ℂ) :
    ‖max (‖a * c - b * c‖ - δ * ‖a‖ ^ 2) 0‖ ≤ δ⁻¹ * ‖c‖ ^ 2 + ‖b * c‖ := by
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  apply max_le _ (by positivity)
  have e : ‖a * c‖ - δ * ‖a‖ ^ 2 ≤ δ⁻¹ * ‖c‖ ^ 2 := by
    rw [norm_mul, inv_mul_eq_div]
    apply (le_div_iff₀ hδ).mpr
    nlinarith [sq_nonneg (δ * ‖a‖ - ‖c‖), sq_nonneg (δ * ‖a‖ + ‖c‖)]
  linarith [norm_sub_le (a*c) (b*c)]

/-- An almost everywhere limit of an eventually L²-bounded sequence is its
weak limit. Pairings here are bilinear over ℂ. -/
theorem weak_L2 (meas : ∀ n, AEStronglyMeasurable (u n) μ)
    (lim : ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (bd : ∀ᶠ n in atTop, MemLp (u n) 2 μ ∧ (∫ z, ‖u n z‖ ^ 2 ∂μ) ≤ C) :
    MemLp v 2 μ ∧ ∀ h : ℂ → ℂ, MemLp h 2 μ →
    Tendsto (fun n => ∫ z, u n z * h z ∂μ) atTop (𝓝 (∫ z, v z * h z ∂μ)) := by
  have hv := energy_limit meas lim bd
  refine ⟨hv, ?_⟩
  intro h hh
  have vi : Integrable (fun z => v z * h z) μ := hv.integrable_mul hh
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hC⟩ := exists_pos_mul_lt (half_pos he) C
  let r (n : ℕ) (z : ℂ) := max (‖u n z * h z - v z * h z‖ - δ * ‖u n z‖ ^ 2) 0
  let b (z : ℂ) := δ⁻¹ * ‖h z‖ ^ 2 + ‖v z * h z‖
  have bi : Integrable b μ := (((square_iff hh.aestronglyMeasurable).mp hh).const_mul _).add vi.norm
  have rm (n : ℕ) : AEStronglyMeasurable (r n) μ :=
    ((((meas n).mul hh.aestronglyMeasurable).sub vi.1).norm.sub
      (((meas n).norm.pow 2).const_mul δ)).sup aestronglyMeasurable_const
  have rb (n : ℕ) : ∀ᵐ z ∂μ, ‖r n z‖ ≤ b z :=
    Eventually.of_forall fun _ => excess_bound hδ _ _ _
  have rl : ∀ᵐ z ∂μ, Tendsto (fun n => r n z) atTop (𝓝 0) := by
    filter_upwards [lim] with z hz
    have hu := (((hz.mul_const (h z)).sub_const (v z * h z)).norm.sub
      ((hz.norm.pow 2).const_mul δ)).max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [sub_self, norm_zero, max_eq_right (by simp; positivity)] at hu
    exact hu
  have tl := tendsto_integral_of_dominated_convergence b rm bi rb (f := fun _ => 0) rl
  rw [integral_zero] at tl
  filter_upwards [bd, tl.eventually (gt_mem_nhds (half_pos he))] with n hn hl
  have ri : Integrable (r n) μ := bi.mono' (rm n) (rb n)
  have ni : Integrable (fun z => u n z * h z) μ := hn.1.integrable_mul hh
  have ei := ((square_iff (meas n)).mp hn.1).const_mul δ
  rw [dist_eq_norm, ← integral_sub ni vi]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le (ri.add ei) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add ri ei, integral_const_mul]
    have e := mul_le_mul_of_nonneg_left hn.2 hδ.le
    linarith
  · apply Eventually.of_forall
    intro z
    exact sub_le_iff_le_add.mp (le_max_left _ _)

end Surface.Weyl
end
