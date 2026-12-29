/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FlagCone

@[expose] public section
noncomputable section
namespace Teichmuller.Hubbard.FlagCone
variable {ι : Type} {R : ι → ι → Prop} (x y : FlagCone R) {i j s : ι}

def OnFace (i j : ι) := ∀ k, k ≠ i → k ≠ j → x.val k = 0

def Compatible (R : ι → ι → Prop) (i j : ι) :=
  ∀ a b, (a=i ∨ a=j) → (b=i ∨ b=j) → ¬R a b

theorem OnFace.axes {x : FlagCone R} (h : x.OnFace i j) {k : ι} (pos : 0 < x.val k) :
    k=i ∨ k=j := or_iff_not_imp_left.mpr fun a => Classical.byContradiction fun b => pos.ne' (h _ a b)

theorem Compatible.sym {i j : ι} (h : Compatible R i j) : Compatible R j i :=
  fun a b p q => h a b p.symm q.symm

theorem Compatible.disjoint {i j a b : ι} (h : Compatible R i j)
    (p : a=i ∨ a=j) (q : b=i ∨ b=j) : ¬ (R a b ∨ R b a) :=
  fun e => e.elim (h a b p q) (h b a q p)

variable [Fintype ι]

theorem dist_face (h : Compatible R i j) (cx : x.OnFace i j) (cy : y.OnFace i j) :
    dist x y = max |x.val i-y.val i| |x.val j-y.val j| := by
  refine le_antisymm ?_ (max_le (x.val_dist y i) (x.val_dist y j))
  have hp : 0 ≤ max |x.val i-y.val i| |x.val j-y.val j| :=
    (abs_nonneg _).trans (le_max_left _ _)
  apply (dist_le_iff x y hp).mpr
  constructor
  · intro k
    by_cases p : k=i
    · rw [p]; exact le_max_left _ _
    by_cases q : k=j
    · rw [q]; exact le_max_right _ _
    rw [cx k p q,cy k p q,sub_zero,abs_zero]; exact hp
  intro a b r p q
  exact (h.disjoint (cx.axes p) (cy.axes q) r).elim

theorem signed_face (h : Compatible R i j) (cx : x.OnFace i j)
    {k : ι} (kk : k=i ∨ k=j) : x.signed k = x.val k := by
  apply x.signed_of_compatible
  intro b r
  by_contra bad
  exact h.disjoint kk (cx.axes ((x.nonneg b).lt_of_ne (Ne.symm bad))) r

theorem mid_face (h : Compatible R i j) (cx : x.OnFace i j) (cy : y.OnFace i j)
    (k : ι) : (mid x y).val k = (x.val k+y.val k)/2 := by
  by_cases m : k=i ∨ k=j
  · rw [mid_val,signed_face x h cx m,signed_face y h cy m,max_eq_right]
    exact div_nonneg (add_nonneg (x.nonneg _) (y.nonneg _)) (by norm_num)
  obtain ⟨p,q⟩ := not_or.mp m
  rw [mid_zero x y k (cx _ p q) (cy _ p q),cx _ p q,cy _ p q]
  norm_num

theorem dist_adjacent (hi : Compatible R i s) (hj : Compatible R s j) (cross : R i j)
    (cx : x.OnFace i s) (cy : y.OnFace s j) :
    dist x y = max (x.val i+y.val j) |x.val s-y.val s| := by
  have xi : y.val i = 0 := by
    by_contra bad
    exact hj i j (cy.axes ((y.nonneg i).lt_of_ne (Ne.symm bad))) (.inr rfl) cross
  have yj : x.val j = 0 := by
    by_contra bad
    exact hi i j (.inl rfl) (cx.axes ((x.nonneg j).lt_of_ne (Ne.symm bad))) cross
  have hp : 0 ≤ max (x.val i+y.val j) |x.val s-y.val s| :=
    (abs_nonneg _).trans (le_max_right _ _)
  apply le_antisymm
  · apply (dist_le_iff x y hp).mpr
    constructor
    · intro k
      by_cases a : k=s
      · rw [a]; exact le_max_right _ _
      by_cases b : k=i
      · rw [b,xi,sub_zero,abs_of_nonneg (x.nonneg i)]
        exact (le_add_of_nonneg_right (y.nonneg j)).trans (le_max_left _ _)
      by_cases c : k=j
      · rw [c,yj,zero_sub,abs_neg,abs_of_nonneg (y.nonneg j)]
        exact (le_add_of_nonneg_left (x.nonneg i)).trans (le_max_left _ _)
      rw [cx k b a,cy k a c,sub_zero,abs_zero]; exact hp
    intro a b r p q
    have ca := cx.axes p
    have cb := cy.axes q
    have aa : a = i := ca.resolve_right fun e => hj.disjoint (.inl e) cb r
    have bb : b = j := cb.resolve_left fun e => hi.disjoint ca (.inr e) r
    rw [aa,bb]; exact le_max_left _ _
  refine max_le ?_ (x.val_dist y s)
  rcases (x.nonneg i).eq_or_lt with h|h
  · linarith [(abs_sub_le_iff.mp (x.val_dist y j)).2]
  rcases (y.nonneg j).eq_or_lt with l|l
  · linarith [(abs_sub_le_iff.mp (x.val_dist y i)).1]
  exact x.cross_dist y (.inl cross) h l

theorem signed_opposite (hi : Compatible R i s) (hj : Compatible R s j)
    (cross : R i j ∨ R j i) (cx : x.OnFace i s) : x.signed j = -x.val i := by
  have e : x.val j = 0 := by
    by_contra bad
    exact hi.disjoint (.inl rfl) (cx.axes ((x.nonneg j).lt_of_ne (Ne.symm bad))) cross
  refine le_antisymm (by simpa [e] using x.signed_le_sub j i cross.symm)
    (x.le_signed (by linarith [x.nonneg i]) ?_)
  intro k r
  by_cases ki : k=i
  · rw [ki,e,zero_sub]
  have ks : k ≠ s := fun h => hj.disjoint (.inr rfl) (.inl h) r
  rw [cx _ ki ks,e,sub_zero]; exact neg_nonpos.mpr (x.nonneg _)

theorem mid_adjacent (hi : Compatible R i s) (hj : Compatible R s j) (cross : R i j)
    (cx : x.OnFace i s) (cy : y.OnFace s j) :
    (mid x y).val s = (x.val s+y.val s)/2 ∧
    (mid x y).val i = max 0 ((x.val i-y.val j)/2) ∧
    (mid x y).val j = max 0 ((y.val j-x.val i)/2) ∧
    (∀ k, k ≠ i → k ≠ s → k ≠ j → (mid x y).val k = 0) := by
  have sy : y.signed i = -y.val j := signed_opposite y hj.sym hi.sym (.inr cross)
    (fun k a b => cy k b a)
  refine ⟨?_,?_,?_,fun k a b c => mid_zero _ _ _ (cx k a b) (cy k b c)⟩
  · rw [mid_val,signed_face x hi cx (.inr rfl),signed_face y hj cy (.inl rfl),max_eq_right]
    exact div_nonneg (add_nonneg (x.nonneg _) (y.nonneg _)) (by norm_num)
  · rw [mid_val,signed_face x hi cx (.inl rfl),sy,sub_eq_add_neg]
  rw [mid_val,signed_opposite x hi hj (.inl cross) cx,signed_face y hj cy (.inr rfl),
    add_comm,sub_eq_add_neg]
end Teichmuller.Hubbard.FlagCone
