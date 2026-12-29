/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import TeichmullerSpace.ThurstonMap

@[expose] public section

/-! # Orbifold weights and the five-point bound -/

open Surface

namespace Thurston.ThurstonMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S] (F : ThurstonMap S)

/-- Every incoming degree divides the weight, also at an infinite weight. -/
theorem iterateDegree_dvd_weight (x : S) (n : ℕ) :
    F.iterateDegree x n ∣ F.weight (F.f^[n] x) := by
  unfold weight
  let A := {m : ℕ | 0 < m ∧ ∀ (z : S) (k : ℕ),
    F.f^[k] z = F.f^[n] x → F.iterateDegree z k ∣ m}
  change F.iterateDegree x n ∣ sInf A
  rcases A.eq_empty_or_nonempty with h | h
  · rw [h, Nat.sInf_empty]
    exact dvd_zero _
  · exact (Nat.sInf_mem h).2 x n rfl

/-- Outside the postcritical set an incoming orbit segment has no branching. -/
theorem iterateDegree_eq_one {x : S} {n : ℕ} (h : F.f^[n] x ∉ F.P) :
    F.iterateDegree x n = 1 := by
  induction n with
  | zero => simp [iterateDegree]
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    rw [iterateDegree_succ, ih (fun hx => h (F.mapsTo_P hx)),
      F.localDegree_one_off_preimage h, one_mul]

theorem weight_eq_one_off_P {y : S} (hy : y ∉ F.P) : F.weight y = 1 := by
  let A := {m : ℕ | 0 < m ∧ ∀ (z : S) (k : ℕ), F.f^[k] z = y → F.iterateDegree z k ∣ m}
  have h1 : 1 ∈ A := by
    refine ⟨Nat.zero_lt_one, fun z k h => ?_⟩
    rw [F.iterateDegree_eq_one (x := z) (n := k) (by rwa [h])]
  exact le_antisymm (Nat.sInf_le h1) (Nat.sInf_mem (show A.Nonempty from ⟨1, h1⟩)).1

/-- Postcritical points have infinite weight or finite weight at least two. -/
theorem weight_on_P {y : S} (hy : y ∈ F.P) : F.weight y = 0 ∨ 2 ≤ F.weight y := by
  obtain ⟨x, hx, n, rfl⟩ := hy
  have hd : F.localDegree x ∣ F.iterateDegree x (n + 1) := by
    exact Finset.dvd_prod_of_mem (fun i => F.localDegree (F.f^[i] x))
      (Finset.mem_range.mpr (Nat.succ_pos n))
  by_cases hw : F.weight (F.f^[n + 1] x) = 0
  · exact Or.inl hw
  exact Or.inr (le_trans hx (Nat.le_of_dvd (Nat.pos_of_ne_zero hw)
    (hd.trans (F.iterateDegree_dvd_weight x (n + 1)))))

theorem mem_P_iff_weight_ne_one (y : S) : y ∈ F.P ↔ F.weight y ≠ 1 := by
  constructor
  · intro h
    have := F.weight_on_P h
    omega
  · exact fun h => by_contra fun hy => h (F.weight_eq_one_off_P hy)

/-- A quantitative form of the Euler characteristic estimate. -/
theorem orbifoldEuler_le : F.orbifoldEuler ≤ 2 - (F.P.ncard : ℝ) / 2 := by
  have hcard : F.P.ncard = F.pcf.toFinset.card := Set.ncard_eq_toFinset_card F.P F.pcf
  unfold orbifoldEuler
  rw [hcard]
  apply sub_le_sub_left
  rw [div_eq_mul_one_div, ← nsmul_eq_mul]
  apply Finset.card_nsmul_le_sum
  intro y hy
  have hm : y ∈ F.P := F.pcf.mem_toFinset.mp hy
  by_cases h : F.weight y = 0
  · rw [ite_eq_left h]
    norm_num
  · rw [ite_eq_right h]
    have h2 : (2 : ℝ) ≤ F.weight y := by exact_mod_cast (F.weight_on_P hm).resolve_left h
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2]

/-- Douady–Hubbard, Section 1. Five or more postcritical points force
negative orbifold Euler characteristic. -/
theorem hyperbolic_of_five_le (h : 5 ≤ F.P.ncard) : F.HyperbolicOrbifold := by
  have hc : (5 : ℝ) ≤ F.P.ncard := by exact_mod_cast h
  exact lt_of_le_of_lt F.orbifoldEuler_le (by linarith)

end Thurston.ThurstonMap
