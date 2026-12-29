/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import TeichmullerSpace

@[expose] public section
/-! # Periods of simple lifts -/
open Set
namespace Surface
/-- For a simple periodic path, every nonnegative return time is a
natural multiple of the period. -/
theorem return_time_nat {X : Type} {u : ℝ → X} {a t : ℝ}
    (ha : 0 < a) (per : Function.Periodic u a) (simple : InjOn u (Ico 0 a))
    (ht : 0 ≤ t) (eq : u t = u 0) : ∃ n : ℕ, t = n * a := by
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ico ha t 0
  rw [zero_add] at hm
  have z := simple hm (show (0 : ℝ) ∈ Ico 0 a from ⟨le_rfl, ha⟩)
    ((per.sub_zsmul_eq m).trans eq)
  rw [zsmul_eq_mul, sub_eq_zero] at z
  have nonneg : 0 ≤ m := by
    rw [z] at ht
    exact Int.cast_nonneg_iff.mp ((mul_nonneg_iff_of_pos_right ha).mp ht)
  exact ⟨m.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg nonneg, ← z]⟩

/-- Count the sheets of a simple closed lift by its successive returns
to one fiber. This gives a period formula from parametrizations alone. -/
theorem period_by_fiber {X Y : Type} {u : ℝ → X} {v : ℝ → Y} {a b : ℝ}
    (f : Y → X) (ha : 0 < a) (hb : 0 < b)
    (pa : Function.Periodic u a) (pb : Function.Periodic v b)
    (sa : InjOn u (Ico 0 a)) (sb : InjOn v (Ico 0 b))
    (comm : ∀ t, f (v t) = u t) :
    b = ((range v ∩ f ⁻¹' {u 0}).ncard : ℝ) * a := by
  have eq : u b = u 0 := by
    rw [← comm, ← comm, show v b = v 0 by simpa using pb 0]
  obtain ⟨k, hk⟩ := return_time_nat ha pa sa hb.le eq
  let lift : Fin k → Y := fun i => v ((i.val : ℝ) * a)
  have bounds (i : Fin k) : (i.val : ℝ) * a ∈ Ico 0 b := by
    refine ⟨by positivity, ?_⟩
    rw [hk]
    exact (mul_lt_mul_iff_of_pos_right ha).mpr (by exact_mod_cast i.isLt)
  have inj : Function.Injective lift := by
    intro i j e
    have h : (i.val : ℝ) = j.val := mul_left_injective₀ ha.ne' (sb (bounds i) (bounds j) e)
    exact Fin.ext (by exact_mod_cast h)
  have whole : range v ∩ f ⁻¹' {u 0} = range lift := by
    ext p
    constructor
    · rintro ⟨⟨t, rfl⟩, h⟩
      change f (v t) = u 0 at h
      obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ico hb t 0
      rw [zero_add] at hm
      have e : u (t - m • b) = u 0 := by rw [← comm, pb.sub_zsmul_eq, h]
      obtain ⟨n, hn⟩ := return_time_nat ha pa sa hm.1 e
      have le := hm.2
      rw [hn, hk] at le
      have lt : n < k := by exact_mod_cast (mul_lt_mul_iff_of_pos_right ha).mp le
      exact ⟨⟨n, lt⟩, (congrArg v hn.symm).trans (pb.sub_zsmul_eq m)⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      change f (v ((i.val : ℝ) * a)) = u 0
      rw [comm, ← nsmul_eq_mul]
      exact pa.nsmul_eq _
  rw [whole, ncard_range_of_injective inj, Nat.card_fin, ← hk]

end Surface
