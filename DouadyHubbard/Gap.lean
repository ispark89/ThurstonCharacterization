/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.ShortSpectrum

@[expose] public section

/-!
# Selecting the lowest gap in the log-length spectrum (DH §8, pp. 286–287)

The gap is open, so spectral values at either endpoint are allowed.
Only the part of the spectrum strictly above the initial cutoff must be finite.
-/
open Set
namespace DouadyHubbard
open Surface

/-- The lowest open interval of width J, with left endpoint at least A
and disjoint from L, has right endpoint b. -/
def LowestGap (L : Set ℝ) (A J b : ℝ) : Prop :=
  0 < J ∧ A ≤ b - J ∧ (∀ w ∈ L, w ≤ b - J ∨ b ≤ w) ∧
    (∀ c, A ≤ c - J → (∀ w ∈ L, w ≤ c - J ∨ c ≤ w) → b ≤ c)

/-- Start at A. If there is a spectral point w inside the proposed open
interval then every feasible left endpoint is at least w. Moving the
cutoff to w strictly reduces the number of remaining spectral values. -/
theorem lowest_gap {L : Set ℝ} {A J : ℝ} {N : ℕ}
    (hf : (L ∩ Set.Ioi A).Finite) (hn : (L ∩ Set.Ioi A).ncard ≤ N) (hj : 0 < J) :
    ∃ b, LowestGap L A J b ∧ b ≤ A + (N + 1 : ℝ) * J := by
  induction N using Nat.strong_induction_on generalizing A with
  | ind N ih =>
    by_cases clear : ∀ w ∈ L, w ≤ A ∨ A + J ≤ w
    · refine ⟨A + J, ⟨hj, by linarith, ?_, ?_⟩, ?_⟩
      · simpa only [add_sub_cancel_right] using clear
      · intro c hc _
        linarith
      · have hmul := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hj.le
        linarith
    push Not at clear
    obtain ⟨w, hw, ha, hb⟩ := clear
    have sub : L ∩ Set.Ioi w ⊂ L ∩ Set.Ioi A :=
      ⟨fun _ h => ⟨h.1, lt_trans ha h.2⟩, fun rev =>
        lt_irrefl w (rev (show w ∈ L ∩ Set.Ioi A from ⟨hw, ha⟩)).2⟩
    let n := (L ∩ Set.Ioi w).ncard
    have lt : n < N := (Set.ncard_lt_ncard sub hf).trans_le hn
    obtain ⟨b, gap, bound⟩ := ih n lt (hf.subset sub.1) le_rfl
    refine ⟨b, ⟨hj, ha.le.trans gap.2.1, gap.2.2.1, ?_⟩, ?_⟩
    · intro c hc cs
      apply gap.2.2.2 c _ cs
      exact (cs w hw).resolve_right (by linarith)
    · have cast : (n : ℝ) + 1 ≤ N := by exact_mod_cast lt
      have hmul := mul_le_mul_of_nonneg_right cast hj.le
      linarith

end DouadyHubbard
