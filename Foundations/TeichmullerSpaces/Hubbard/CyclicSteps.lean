/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ChainShortening

@[expose] public section
noncomputable section
namespace Teichmuller.Hubbard.ShorteningData
variable {Y : Type} (B : ShorteningData Y)
  {N i : ℕ} {p q : ℕ → Y}

variable {M : ℕ}

theorem chain_gen (H : ℕ → ℕ → Y) (adj : ∀ t < M, B.close N (H t) (H (t+1))) :
    Relation.EqvGen (B.close N) (H 0) (H M) := by
  induction M with
  | zero => exact .refl _
  | succ m ih =>
    exact .trans _ _ _ (ih fun t ht => adj t (by omega)) (.rel _ _ (adj m (by omega)))

private theorem loop_mod {N i : ℕ} (endp : p 0 = p N) (h : i ≤ N) :
    p (i % N) = p i := by
  rcases h.eq_or_lt with rfl|l
  · rw [Nat.mod_self]; exact endp
  rw [Nat.mod_eq_of_lt l]

theorem repeated_straight (n : 2 ≤ N) (endp : p 0 = p N) (s : B.straight N p)
    (seam : B.mid (p (N-1)) (p 1) = p 0) (L : ℕ) :
    B.straight L (fun i => p (i%N)) := by
  intro i _
  have il := Nat.mod_lt i (by omega : 0 < N)
  change B.mid (p (i%N)) (p ((i+2)%N)) = p ((i+1)%N)
  rw [← Nat.mod_add_mod,← Nat.mod_add_mod i N 1,loop_mod endp (by omega : i%N+1 ≤ N)]
  by_cases lt : i%N+2 ≤ N
  · rw [loop_mod endp lt]
    exact s _ lt
  rw [show i%N+2=N+1 by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : 1 < N),
    show i%N+1=N by omega,show i%N=N-1 by omega,seam,endp]

theorem repeated_edge (n : 0 < N) (endp : p 0 = p N)
    (v : ∀ i < N, B.d (p i) (p (i+1)) ≤ B.ρ/2) (i : ℕ) :
    B.d (p (i%N)) (p ((i+1)%N)) ≤ B.ρ/2 := by
  have il := Nat.mod_lt i n
  rw [← Nat.mod_add_mod,loop_mod endp (by omega : i%N+1 ≤ N)]
  exact v _ il

theorem repeated_len (endp : p 0 = p N) (k : ℕ) :
    B.len (k*N) (fun i => p (i%N)) = (k:ℝ) * B.len N p := by
  induction k with
  | zero => simp [len]
  | succ k ih =>
    rw [Nat.succ_mul,len,Finset.sum_range_add]
    unfold len at ih
    rw [ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    have jl := Finset.mem_range.mp hj
    rw [Nat.mul_add_mod_self_right,Nat.add_assoc,
      Nat.mul_add_mod_self_right,loop_mod endp jl.le,loop_mod endp (by omega : j+1 ≤ N)]

/-- Spend time at the two ends of a long periodic chain ascending and descending
the homotopy. The middle traverses the competing loop many times. -/
def ramp (L t i : ℕ) := min t (min i (L-i))

def anchor (N L : ℕ) (h : ℕ → ℕ → Y) (t i : ℕ) := h (ramp L t i) (i%N)

theorem anchor_valid (h : ℕ → ℕ → Y) (n : 0 < N)
    (v : ∀ t ≤ M, (∀ i < N, B.d (h t i) (h t (i+1)) ≤ B.ρ/2) ∧ h t 0 = h t N)
    (adj : ∀ t < M, ∀ i ≤ N, B.d (h t i) (h (t+1) i) ≤ B.ρ/2)
    (L : ℕ) {t : ℕ} (ht : t ≤ M) :
    B.valid L (anchor N L h t) := by
  intro i _
  let a := ramp L t i
  let b := ramp L t (i+1)
  have am : a ≤ M := (min_le_left _ _).trans ht
  have bm : b ≤ M := (min_le_left _ _).trans ht
  let j := (i+1)%N
  have jl : j ≤ N := (Nat.mod_lt _ n).le
  have h₁ : B.d (h a (i%N)) (h a j) ≤ B.ρ/2 :=
    B.repeated_edge n (v a am).2 (v a am).1 i
  have h₂ : B.d (h a j) (h b j) ≤ B.ρ/2 := by
    rcases lt_trichotomy a b with l|l|l
    · rw [show b = a+1 by simp only [a,b,ramp] at *; omega]
      exact adj a (by omega) _ jl
    · rw [l,B.refl]; linarith [B.pos]
    rw [show a = b+1 by simp only [a,b,ramp] at *; omega,B.symm]
    exact adj b (by omega) _ jl
  exact (B.adjacent (h₁.trans (by linarith [B.pos])) (h₂.trans (by linarith [B.pos]))).trans
    (by linarith)

theorem anchor_gen (h : ℕ → ℕ → Y) (n : 0 < N)
    (v : ∀ t ≤ M, (∀ i < N, B.d (h t i) (h t (i+1)) ≤ B.ρ/2) ∧ h t 0 = h t N)
    (adj : ∀ t < M, ∀ i ≤ N, B.d (h t i) (h (t+1) i) ≤ B.ρ/2)
    (L : ℕ) :
    Relation.EqvGen (B.close L) (fun i => h 0 (i%N)) (anchor N L h M) := by
  have e : (fun i => h 0 (i%N)) = anchor N L h 0 := by funext i; simp [anchor,ramp]
  rw [e]
  apply B.chain_gen
  intro t ht
  refine ⟨B.anchor_valid h n v adj L ht.le,B.anchor_valid h n v adj L ht,
    by simp [anchor,ramp],by simp [anchor,ramp],?_⟩
  intro i _
  let a := ramp L t i
  let b := ramp L (t+1) i
  have am : a ≤ t := min_le_left _ _
  change B.d (h a (i%N)) (h b (i%N)) ≤ B.ρ
  rcases (show a = b ∨ b = a+1 by simp only [a,b,ramp]; omega) with l|l
  · rw [l,B.refl]; exact B.pos.le
  rw [l]
  exact (adj a (am.trans_lt ht) _ (Nat.mod_lt _ n).le).trans (by linarith [B.pos])

theorem middle_lower (D k : ℕ) (p : ℕ → Y) :
    B.len k (fun i => p (D+i)) ≤ B.len (D+k+D) p := by
  unfold len
  rw [Finset.sum_range_add,Finset.sum_range_add]
  simp only [Nat.add_assoc]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ => B.nonneg _ _)) (Finset.sum_nonneg fun _ _ => B.nonneg _ _)

theorem cap_upper (D k : ℕ) (p : ℕ → Y) (v : B.valid (D+k+D) p) :
    B.len (D+k+D) p ≤ B.len k (fun i => p (D+i)) + 2*(D:ℝ)*B.ρ := by
  have bound (j : ℕ) (hj : j ≤ D+k) :
      (∑ i ∈ Finset.range D, B.d (p (j+i)) (p (j+i+1))) ≤ (D:ℝ)*B.ρ := by
    simpa only [Finset.card_range,nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul (Finset.range D)
        (fun i => B.d (p (j+i)) (p (j+i+1))) B.ρ
        fun i hi => v _ (by have := Finset.mem_range.mp hi; omega))
  have l := bound 0 (by omega)
  have r := bound (D+k) le_rfl
  unfold len
  rw [Finset.sum_range_add,Finset.sum_range_add]
  simp only [Nat.zero_add,Nat.add_assoc] at l r ⊢
  linarith

end Teichmuller.Hubbard.ShorteningData
