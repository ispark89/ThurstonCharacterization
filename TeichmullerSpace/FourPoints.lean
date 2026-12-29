/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Orbifold

@[expose] public section
/-! # The orbifold test for four marked points -/
open Surface
namespace Thurston.ThurstonMap
variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S] (F : ThurstonMap S)

/-- A fixed critical point has infinite weight (encoded by zero). -/
theorem weight_fixed_critical {x : S} (hx : Function.IsFixedPt F.f x)
    (hd : 1 < F.localDegree x) : F.weight x = 0 := by
  have prod (n : ℕ) : F.iterateDegree x n = F.localDegree x ^ n := by
    induction n with
    | zero => simp [iterateDegree]
    | succ n ih =>
      have e : F.f^[n] x = x := hx.iterate n
      rw [iterateDegree_succ, ih, e, pow_succ]
  by_contra hn
  let n := F.weight x
  have e : F.f^[n] x = x := hx.iterate n
  have dvd := F.iterateDegree_dvd_weight x n
  rw [prod, e] at dvd
  have le : F.localDegree x ^ n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dvd
  exact (not_le.mpr (Nat.lt_two_pow_self (n := n)))
    ((Nat.pow_le_pow_left hd n).trans le)

/-- For exactly four marks, the only exception is signature (2,2,2,2). -/
theorem hyperbolic_four_iff (hc : F.P.ncard = 4) :
    F.HyperbolicOrbifold ↔ ∃ x ∈ F.P, F.weight x ≠ 2 := by
  have card : F.pcf.toFinset.card = 4 := (Set.ncard_eq_toFinset_card F.P F.pcf).symm.trans hc
  let w := fun y : S => 1 - if F.weight y = 0 then (0 : ℝ) else 1 / (F.weight y : ℝ)
  have two : ∑ _y ∈ F.pcf.toFinset, (1/2 : ℝ) = 2 := by
    rw [Finset.sum_const, card, nsmul_eq_mul]
    norm_num
  change (2 : ℝ) - ∑ y ∈ F.pcf.toFinset, w y < 0 ↔ _
  rw [sub_neg, ← two]
  constructor
  · intro lt
    by_contra! h
    apply (ne_of_lt lt)
    apply Finset.sum_congr rfl
    intro y hy
    simp [w, h y (F.pcf.mem_toFinset.mp hy)]
    norm_num
  · rintro ⟨x, hx, he⟩
    apply Finset.sum_lt_sum
    · intro y hy
      rcases F.weight_on_P (F.pcf.mem_toFinset.mp hy) with hy | hy
      · simp [w, hy]
        norm_num
      have h2 : (2 : ℝ) ≤ F.weight y := by exact_mod_cast hy
      rw [show w y = 1 - 1 / (F.weight y : ℝ) by simp [w, show F.weight y ≠ 0 by omega]]
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2]
    · refine ⟨x, F.pcf.mem_toFinset.mpr hx, ?_⟩
      rcases F.weight_on_P hx with h | h
      · norm_num [w, h]
      have ht : (2 : ℝ) < F.weight x := by exact_mod_cast (lt_of_le_of_ne h (Ne.symm he))
      rw [show w x = 1 - 1 / (F.weight x : ℝ) by simp [w, show F.weight x ≠ 0 by omega]]
      linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) ht]

end Thurston.ThurstonMap
