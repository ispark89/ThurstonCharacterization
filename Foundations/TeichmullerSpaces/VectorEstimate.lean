/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace

@[expose] public section

/-! # The numerical step in DH Proposition 8.2

A uniform bound on the row sums of the power absorbs the additive error
once the maximum reciprocal length exceeds twice that error. -/

open Matrix
namespace Surface

theorem vector_decreases {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (pos : ∀ i j, 0 ≤ A i j)
    (rows : ∀ i, (∑ j, (A ^ m) i j) < (1 / 2 : ℝ))
    {v v' : Fin n → ℝ} {K V : ℝ}
    (hpos : 0 < V) (h : 2 * K < V) (bound : ∀ i, v i ≤ V)
    (err : ∀ i, v' i ≤ (A ^ m *ᵥ v) i + K) : ∀ i, v' i < V := by
  intro i
  have hrow : (A ^ m *ᵥ v) i ≤ (∑ j, (A ^ m) i j) * V := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (bound j) (Matrix.pow_apply_nonneg pos m i j)
  linarith [err i, mul_lt_mul_of_pos_right (rows i) hpos]

end Surface
