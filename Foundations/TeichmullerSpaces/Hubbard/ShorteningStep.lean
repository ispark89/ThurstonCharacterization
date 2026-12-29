/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ShorteningData

@[expose] public section
noncomputable section
namespace Teichmuller.Hubbard.ShorteningData
variable {Y : Type} (B : ShorteningData Y)
  {N i : ℕ} {p q : ℕ → Y}

def smooth (N : ℕ) (p : ℕ → Y) : ℕ → Y
  | 0 => p 0
  | i+1 => if i+1 < N then B.mid (p i) (p (i+2)) else p (i+1)

@[simp] theorem smooth_zero (N : ℕ) (p : ℕ → Y) : B.smooth N p 0 = p 0 := rfl

@[simp] theorem smooth_end (N : ℕ) (p : ℕ → Y) : B.smooth N p N = p N := by
  cases N <;> simp [smooth]

theorem smooth_mid (p : ℕ → Y) (h : i+1 < N) :
    B.smooth N p (i+1) = B.mid (p i) (p (i+2)) := by simp [smooth,h]

theorem smooth_fixed (s : B.straight N p) : B.smooth N p = p := by
  funext i
  cases i with
  | zero => rfl
  | succ j =>
    simp only [smooth]
    split
    · exact s j (by omega)
    · rfl

theorem adjacent {a b c : Y} (h : B.d a b ≤ B.ρ) (j : B.d b c ≤ B.ρ) :
    B.d a c ≤ B.d a b + B.d b c :=
  B.triangle a b c (by linarith [B.pos]) (by linarith [B.pos])

theorem quad {a b c e : Y} (ab : B.d a b ≤ 2*B.ρ) (ac : B.d a c ≤ 2*B.ρ)
    (be : B.d b e ≤ 2*B.ρ) (ce : B.d c e ≤ 2*B.ρ) :
    B.d (B.mid a b) (B.mid c e) ≤ (B.d a c + B.d b e)/2 := by
  have h := B.pos
  apply B.avg <;> try linarith
  · linarith [B.triangle a b e (by linarith) (by linarith)]
  · linarith [B.triangle b a c (by rw [B.symm]; linarith) (by linarith),B.symm b a]

theorem span (v : B.valid N p) (h : i+1 < N) :
    B.d (p i) (p (i+2)) ≤ 2*B.ρ := by
  have a := v i (by omega)
  have b := v (i+1) h
  linarith [B.adjacent a b]

def flux (N : ℕ) (p : ℕ → Y) : ℕ → ℝ
  | 0 => 0
  | i+1 => if i+1 < N then (B.d (p i) (p (i+1)) - B.d (p (i+1)) (p (i+2))) / 2 else 0

@[simp] theorem flux_zero (N : ℕ) (p : ℕ → Y) : B.flux N p 0 = 0 := rfl

@[simp] theorem flux_end (N : ℕ) (p : ℕ → Y) : B.flux N p N = 0 := by
  cases N <;> simp [flux]

theorem flux_mid (p : ℕ → Y) (h : i+1 < N) :
    B.flux N p (i+1) = (B.d (p i) (p (i+1)) - B.d (p (i+1)) (p (i+2))) / 2 :=
  by simp [flux,h]

theorem edge (v : B.valid N p) (hi : i < N) :
    B.d (B.smooth N p i) (B.smooth N p (i+1)) ≤
      B.d (p i) (p (i+1)) + (B.flux N p i - B.flux N p (i+1)) ∧
    B.d (p i) (p (i+1)) + (B.flux N p i - B.flux N p (i+1)) ≤ B.ρ := by
  have h := B.pos
  have m := v i hi
  rcases (show i+1 ≤ N from hi).eq_or_lt with e|e
  · subst N
    rw [B.smooth_end,B.flux_end]
    cases i with
    | zero => simp [m]
    | succ j =>
      have l := v j (by omega)
      rw [B.smooth_mid p hi,B.flux_mid p hi]
      have d := B.span v hi
      have b := B.quad d d (c := p (j+2)) (e := p (j+2))
        (by rw [B.refl]; linarith) (by rw [B.refl]; linarith)
      rw [B.same,B.refl] at b
      constructor <;> linarith [B.adjacent l m]
  · rw [B.smooth_mid p e,B.flux_mid p e]
    have r := v (i+1) e
    have d := B.span v e
    cases i with
    | zero =>
      rw [B.smooth_zero,B.flux_zero]
      have b := B.quad (a := p 0) (b := p 0) (by rw [B.refl]; linarith)
        (by rw [B.refl]; linarith) d d
      rw [B.same,B.refl] at b
      constructor <;> linarith [B.adjacent m r]
    | succ j =>
      have l := v j (by omega)
      rw [B.smooth_mid p hi,B.flux_mid p hi]
      have b := B.quad (B.span v hi) (by linarith) (by linarith) d
      constructor <;> linarith

theorem smooth_valid (v : B.valid N p) : B.valid N (B.smooth N p) :=
  fun _ hi => (B.edge v hi).1.trans (B.edge v hi).2

theorem smooth_len (v : B.valid N p) : B.len N (B.smooth N p) ≤ B.len N p := by
  have le := Finset.sum_le_sum (s := Finset.range N)
    (fun i h => (B.edge v (Finset.mem_range.mp h)).1)
  rwa [Finset.sum_add_distrib,Finset.sum_range_sub',B.flux_zero,B.flux_end,
    sub_zero,add_zero] at le

theorem smooth_avg (c : B.close N p q) (h : i+1 < N) :
    B.d (B.smooth N p (i+1)) (B.smooth N q (i+1)) ≤
      (B.d (p i) (q i) + B.d (p (i+2)) (q (i+2))) / 2 := by
  rw [B.smooth_mid p h,B.smooth_mid q h]
  exact B.quad (B.span c.1 h)
    ((c.2.2.2.2 i (by omega)).trans (by linarith [B.pos]))
    ((c.2.2.2.2 (i+2) (by omega)).trans (by linarith [B.pos])) (B.span c.2.1 h)

theorem smooth_close (c : B.close N p q) : B.close N (B.smooth N p) (B.smooth N q) := by
  refine ⟨B.smooth_valid c.1,B.smooth_valid c.2.1,c.2.2.1,by simpa using c.2.2.2.1,?_⟩
  intro j hj
  rcases hj.eq_or_lt with rfl|lt
  · simpa using c.2.2.2.2 _ le_rfl
  cases j with
  | zero => exact c.2.2.2.2 0 (by omega)
  | succ i =>
    exact (B.smooth_avg c lt).trans (by linarith [c.2.2.2.2 i (by omega),c.2.2.2.2 (i+2) (by omega)])

theorem iter_close (c : B.close N p q) (k : ℕ) :
    B.close N ((B.smooth N)^[k] p) ((B.smooth N)^[k] q) := by
  induction k with
  | zero => exact c
  | succ k ih => simpa only [Function.iterate_succ_apply'] using B.smooth_close ih

theorem iter_len (v : B.valid N p) (k : ℕ) : B.len N ((B.smooth N)^[k] p) ≤ B.len N p := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (B.smooth_valid v)).trans (B.smooth_len v)

end Teichmuller.Hubbard.ShorteningData
