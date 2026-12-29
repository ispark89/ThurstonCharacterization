/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.CyclicSteps

@[expose] public section
noncomputable section
namespace Teichmuller.Hubbard.ShorteningData
variable {Y : Type} (B : ShorteningData Y)
  {N i : ℕ} {p q : ℕ → Y}

/-- A periodic straight chain minimizes length among sufficiently finely
sampled free homotopies. Repeating the middle k times absorbs the fixed
length cost of anchoring the two ends along the homotopy. -/
theorem periodic_shortest {M : ℕ} (h : ℕ → ℕ → Y) (n : 2 ≤ N)
    (v : ∀ t ≤ M, (∀ i < N, B.d (h t i) (h t (i+1)) ≤ B.ρ/2) ∧ h t 0 = h t N)
    (adj : ∀ t < M, ∀ i ≤ N, B.d (h t i) (h (t+1) i) ≤ B.ρ/2)
    (s : B.straight N (h 0)) (seam : B.mid (h 0 (N-1)) (h 0 1) = h 0 0) :
    B.len N (h 0) ≤ B.len N (h M) := by
  have np : 0 < N := by omega
  let D := M * N
  have md : M ≤ D := Nat.le_mul_of_pos_right M np
  have hv := v 0 (Nat.zero_le M)
  by_contra! bad
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(D:ℝ)*B.ρ/(B.len N (h 0)-B.len N (h M)))
  have high := (div_lt_iff₀ (sub_pos.mpr bad)).mp hk
  let L := D+k*N+D
  let p := fun i : ℕ => h 0 (i%N)
  let q := anchor N L h M
  have vp : B.valid L p :=
    fun j _ => (B.repeated_edge np hv.2 hv.1 j).trans (by linarith [B.pos])
  have vq : B.valid L q := B.anchor_valid h np v adj _ le_rfl
  have comp : B.len L p ≤ B.len L q := B.shortest vp
    (B.repeated_straight n hv.2 s seam L) (B.anchor_gen h np v adj L)
  have lo := B.middle_lower D (k*N) p
  have up := B.cap_upper D (k*N) q vq
  have left : B.len (k*N) (fun i => p (D+i)) = (k:ℝ)*B.len N (h 0) := by
    simp only [p,D,Nat.mul_add_mod_self_right]
    exact B.repeated_len hv.2 k
  have right : B.len (k*N) (fun i => q (D+i)) = (k:ℝ)*B.len N (h M) := by
    rw [← B.repeated_len (v M le_rfl).2 k]
    have mid (i : ℕ) (hi : i ≤ k*N) : q (D+i) = h M (i%N) := by
      have r : ramp L M (D+i) = M := by unfold ramp L; omega
      unfold q anchor
      rw [r]
      simp only [D,Nat.mul_add_mod_self_right]
    unfold len
    apply Finset.sum_congr rfl
    intro i hi
    have il := Finset.mem_range.mp hi
    dsimp only
    rw [mid i il.le,mid (i+1) il]
  rw [left] at lo
  rw [right] at up
  exact high.not_ge (by linarith [lo.trans (comp.trans up)])
end Teichmuller.Hubbard.ShorteningData
