/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.FourPoints

@[expose] public section
/-! # Orbifold weights along orbits

Weights satisfy the divisibility relation for a branched map of
orbifolds. In particular a periodic critical orbit has infinite weight,
encoded here by the natural number zero.
-/
open Surface
namespace Thurston.ThurstonMap
variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S] (F : ThurstonMap S)

/-- The least positive common multiple used to define the weight divides
every common multiple. The proof uses closure under taking gcd. -/
theorem weight_dvd {y : S} {m : ℕ}
    (h : ∀ (x : S) (n : ℕ), F.f^[n] x = y → F.iterateDegree x n ∣ m) :
    F.weight y ∣ m := by
  by_cases hm : m = 0
  · rw [hm]; exact dvd_zero _
  let A := {k : ℕ | 0 < k ∧ ∀ (x : S) (n : ℕ), F.f^[n] x = y → F.iterateDegree x n ∣ k}
  have hw : F.weight y ∈ A :=
    Nat.sInf_mem (show A.Nonempty from ⟨m, Nat.pos_of_ne_zero hm, h⟩)
  have hg : Nat.gcd (F.weight y) m ∈ A :=
    ⟨Nat.gcd_pos_of_pos_left _ hw.1, fun x n he => Nat.dvd_gcd (hw.2 x n he) (h x n he)⟩
  exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm (Nat.gcd_le_left _ hw.1) (Nat.sInf_le hg))

/-- The orbifold weight at the image is divisible by the local degree
times the weight at the source. -/
theorem weight_mul_localDegree_dvd (x : S) :
    F.weight x * F.localDegree x ∣ F.weight (F.f x) := by
  have dv : F.localDegree x ∣ F.weight (F.f x) := by
    simpa [iterateDegree] using F.iterateDegree_dvd_weight x 1
  obtain ⟨m, hm⟩ := dv
  rw [hm, Nat.mul_comm (F.localDegree x)]
  apply Nat.mul_dvd_mul_right
  apply F.weight_dvd
  intro z n hz
  have hd := F.iterateDegree_dvd_weight z (n+1)
  rw [iterateDegree_succ, Function.iterate_succ_apply', hz, hm,
    Nat.mul_comm (F.localDegree x)] at hd
  exact Nat.dvd_of_mul_dvd_mul_right (F.model x).1 hd

theorem weight_mul_iterateDegree_dvd (x : S) (n : ℕ) :
    F.weight x * F.iterateDegree x n ∣ F.weight (F.f^[n] x) := by
  induction n with
  | zero => simp [iterateDegree]
  | succ n ih =>
    rw [iterateDegree_succ, ← Nat.mul_assoc, Function.iterate_succ_apply']
    exact (Nat.mul_dvd_mul_right ih _).trans (F.weight_mul_localDegree_dvd _)

theorem weight_forward_zero {x : S} (h : F.weight x = 0) : F.weight (F.f x) = 0 := by
  have hd := F.weight_mul_localDegree_dvd x
  rwa [h, zero_mul, Nat.zero_dvd] at hd

theorem weight_iterate_zero {x : S} (h : F.weight x = 0) (n : ℕ) :
    F.weight (F.f^[n] x) = 0 := by
  have hd := F.weight_mul_iterateDegree_dvd x n
  rwa [h, zero_mul, Nat.zero_dvd] at hd

theorem weight_periodic_critical {x : S} {n : ℕ} (hn : 0 < n)
    (hx : F.f^[n] x = x) (hc : 1 < F.localDegree x) : F.weight x = 0 := by
  have hd := F.weight_mul_iterateDegree_dvd x n
  rw [hx] at hd
  have dvd : F.localDegree x ∣ F.iterateDegree x n :=
    Finset.dvd_prod_of_mem (fun i => F.localDegree (F.f^[i] x)) (Finset.mem_range.mpr hn)
  have pos : 0 < F.iterateDegree x n := Finset.prod_pos fun i _ => (F.model _).1
  by_contra he
  have hp := Nat.pos_of_ne_zero he
  have lt := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hc (Nat.le_of_dvd pos dvd)) hp
  rw [mul_one] at lt
  exact lt.not_ge (Nat.le_of_dvd hp hd)

/-- Infinite weights each contribute one to the Euler characteristic defect. -/
theorem hyperbolic_three_zero (hc : F.P.ncard = 3) (hw : ∀ y ∈ F.P, F.weight y = 0) :
    F.HyperbolicOrbifold := by
  have card : F.pcf.toFinset.card = 3 := (Set.ncard_eq_toFinset_card F.P F.pcf).symm.trans hc
  have hs : ∑ y ∈ F.pcf.toFinset,
      (1 - if F.weight y = 0 then (0 : ℝ) else 1 / (F.weight y : ℝ)) =
      ∑ _y ∈ F.pcf.toFinset, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro y hy
    simp [hw y (F.pcf.mem_toFinset.mp hy)]
  unfold HyperbolicOrbifold orbifoldEuler
  rw [hs, Finset.sum_const, card, nsmul_eq_mul]
  norm_num

end Thurston.ThurstonMap
