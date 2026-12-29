/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.SimplePairBound

@[expose] public section
/-! # Sharp near-two bound on L² ∩ Lᵖ.
Use mathlib's single sequence of simple approximants simultaneously
in the L² and Lᵖ norms, and pass the actual bilinear form to the limit. -/
open MeasureTheory Set Filter Topology Complex
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

def commonApprox (F : PlaneLp 2) (n : ℕ) : SimpleFunc ℂ ℂ :=
  SimpleFunc.approxOn (⇑F) (Lp.stronglyMeasurable F).measurable (range (⇑F) ∪ {0}) 0 (by simp) n

theorem commonApprox_memLp (F : PlaneLp 2) {p : ℝ≥0∞} (hF : MemLp F p volume) (n : ℕ) :
    MemLp (commonApprox F n) p volume :=
  SimpleFunc.memLp_approxOn_range (Lp.stronglyMeasurable F).measurable hF n

def commonApproxLp (F : PlaneLp 2) {p : ℝ≥0∞} (hF : MemLp F p volume) (n : ℕ) : PlaneLp p :=
  (commonApprox_memLp F hF n).toLp (commonApprox F n)

theorem commonApproxLp_tendsto (F : PlaneLp 2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hF : MemLp F p volume) :
    Tendsto (commonApproxLp F hF) atTop (𝓝 (hF.toLp (⇑F))) :=
  SimpleFunc.tendsto_approxOn_range_Lp hp (Lp.stronglyMeasurable F).measurable hF

theorem commonApproxLp_tendsto_two (F : PlaneLp 2) :
    Tendsto (commonApproxLp F (Lp.memLp F)) atTop (𝓝 F) := by
  have h := commonApproxLp_tendsto F ENNReal.ofNat_ne_top (Lp.memLp F)
  rwa [Lp.toLp_coeFn] at h

theorem eLpNorm_toLp_eq_norm {f : ℂ → ℂ} {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hf : MemLp f p volume) (hg : MemLp f q volume) :
    eLpNorm (hf.toLp f) q volume = ENNReal.ofReal ‖hg.toLp f‖ := by
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
  exact eLpNorm_congr_ae (hf.coeFn_toLp.trans hg.coeFn_toLp.symm)

theorem commonApproxLp_eLpNorm (F : PlaneLp 2) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hF : MemLp F q volume) (n : ℕ) :
    eLpNorm (commonApproxLp F (Lp.memLp F) n) q volume =
      ENNReal.ofReal ‖commonApproxLp F hF n‖ :=
  eLpNorm_toLp_eq_norm _ _

theorem commonApprox_eLpNorm_tendsto (F : PlaneLp 2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hF : MemLp F p volume) :
    Tendsto (fun n => eLpNorm (commonApproxLp F (Lp.memLp F) n) p volume) atTop
      (𝓝 (eLpNorm F p volume)) := by
  have hn : eLpNorm F p volume = ENNReal.ofReal ‖hF.toLp (⇑F)‖ := by
    rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
    exact eLpNorm_congr_ae hF.coeFn_toLp.symm
  rw [hn]
  simp only [commonApproxLp_eLpNorm F hF]
  exact (ENNReal.continuous_ofReal.tendsto _).comp (commonApproxLp_tendsto F hp hF).norm

end Quasiconformal.AhlforsBers
end
