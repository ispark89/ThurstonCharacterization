/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FlagQuadrants
public import Foundations.TeichmullerSpaces.Hubbard.GlobalMid

@[expose] public section
open Set Filter Topology
noncomputable section
namespace Teichmuller.Hubbard.Wedge

inductive Axis | east | north | west | south
  deriving DecidableEq, Fintype

open Axis

def conflict (corner : Prop) (a b : Axis) :=
  (a = east ∧ b = west) ∨ (a = north ∧ b = south) ∨
  (corner ∧ a = west ∧ b = south)

abbrev Cone (corner : Prop) := FlagCone (conflict corner)
variable {C : Prop} (x y : Cone C)

def X := x.val east - x.val west
def Y := x.val north - x.val south

private theorem signed_axis (i j : Axis) (r : conflict C i j ∨ conflict C j i)
    (h : ∀ k, conflict C i k ∨ conflict C k i → k = j) :
    x.signed i = x.val i - x.val j := by
  refine le_antisymm (x.signed_le_sub i j r) (x.le_signed (sub_le_self _ (x.nonneg j)) ?_)
  intro k hk
  rw [h _ hk]

theorem signed_e : x.signed east = X x :=
  signed_axis x east west (.inl (.inl ⟨rfl,rfl⟩)) (by intro k h; simp [conflict] at h; exact h)
theorem signed_n : x.signed north = Y x :=
  signed_axis x north south (.inl (.inr (.inl ⟨rfl,rfl⟩))) (by intro k h; simp [conflict] at h; exact h)

theorem recover_e : max 0 (X x) = x.val east := by rw [← signed_e]; exact x.recover _
theorem recover_n : max 0 (Y x) = x.val north := by rw [← signed_n]; exact x.recover _
theorem recover_w : max 0 (-X x) = x.val west := by
  rcases x.flag east west (.inl ⟨rfl,rfl⟩) with h|h
  · simp [X,h,max_eq_right (x.nonneg west)]
  simp [X,h,max_eq_left (neg_nonpos.mpr (x.nonneg east))]
theorem recover_s : max 0 (-Y x) = x.val south := by
  rcases x.flag north south (.inr (.inl ⟨rfl,rfl⟩)) with h|h
  · simp [Y,h,max_eq_right (x.nonneg south)]
  simp [Y,h,max_eq_left (neg_nonpos.mpr (x.nonneg north))]

theorem sign_w (h : ¬ C ∨ 0 ≤ Y x) : x.signed west = -X x := by
  have r : conflict C east west := .inl ⟨rfl,rfl⟩
  refine le_antisymm (by rw [← signed_e]; linarith [x.signed_add_nonpos _ _ r])
    (x.le_signed (by unfold X; linarith [x.nonneg east]) ?_)
  intro k hk
  simp [conflict] at hk
  rcases hk with ⟨c,rfl⟩|rfl
  · have a : x.val south = 0 := by
      rw [← recover_s,max_eq_left (neg_nonpos.mpr (h.resolve_left (not_not.mpr c)))]
    unfold X; linarith [x.nonneg east]
  unfold X; linarith

theorem sign_s (h : ¬ C ∨ 0 ≤ X x) : x.signed south = -Y x := by
  have r : conflict C north south := .inr (.inl ⟨rfl,rfl⟩)
  refine le_antisymm (by rw [← signed_n]; linarith [x.signed_add_nonpos _ _ r])
    (x.le_signed (by unfold Y; linarith [x.nonneg north]) ?_)
  intro k hk
  simp [conflict] at hk
  rcases hk with rfl|⟨c,rfl⟩
  · unfold Y; linarith
  have a : x.val west = 0 := by
    rw [← recover_w,max_eq_left (neg_nonpos.mpr (h.resolve_left (not_not.mpr c)))]
  unfold Y; linarith [x.nonneg north]

theorem cont_X : Continuous (X (C := C)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,← signed_e,← signed_e,NNReal.coe_one,one_mul]
  exact x.signed_dist y _
theorem cont_Y : Continuous (Y (C := C)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,← signed_n,← signed_n,NNReal.coe_one,one_mul]
  exact x.signed_dist y _

theorem wedge (c : C) : 0 ≤ X x ∨ 0 ≤ Y x := by
  rcases x.flag west south (.inr (.inr ⟨c,rfl,rfl⟩)) with h|h
  · left; rw [X,h,sub_zero]; exact x.nonneg _
  right; rw [Y,h,sub_zero]; exact x.nonneg _

theorem sign_w' (c : C) (h : 0 ≤ X x) :
    x.signed west = min (-X x) (Y x) := by
  have w : x.val west = 0 := by rw [← recover_w,max_eq_left (neg_nonpos.mpr h)]
  have r : conflict C west south := .inr (.inr ⟨c,rfl,rfl⟩)
  have e : conflict C east west := .inl ⟨rfl,rfl⟩
  refine le_antisymm (le_min ?_ ?_) (x.le_signed ?_ ?_)
  · rw [← signed_e]; linarith [x.signed_add_nonpos _ _ e]
  · unfold Y; linarith [x.signed_le_sub west south (.inl r),x.nonneg north]
  · linarith [min_le_left (-X x) (Y x)]
  intro k hk
  simp [conflict] at hk
  rcases hk with ⟨_,rfl⟩|rfl
  · rw [w,zero_sub,← recover_s]
    apply le_neg.mpr
    apply max_le <;> linarith [min_le_left (-X x) (Y x),min_le_right (-X x) (Y x)]
  simpa [X,sub_eq_add_neg,add_comm] using min_le_left (-X x) (Y x)

theorem sign_s' (c : C) (h : 0 ≤ Y x) :
    x.signed south = min (-Y x) (X x) := by
  have w : x.val south = 0 := by rw [← recover_s,max_eq_left (neg_nonpos.mpr h)]
  have r : conflict C west south := .inr (.inr ⟨c,rfl,rfl⟩)
  have e : conflict C north south := .inr (.inl ⟨rfl,rfl⟩)
  refine le_antisymm (le_min ?_ ?_) (x.le_signed ?_ ?_)
  · rw [← signed_n]; linarith [x.signed_add_nonpos _ _ e]
  · unfold X; linarith [x.signed_le_sub south west (.inr r),x.nonneg east]
  · linarith [min_le_left (-Y x) (X x)]
  intro k hk
  simp [conflict] at hk
  rcases hk with rfl|⟨_,rfl⟩
  · simpa [Y,sub_eq_add_neg,add_comm] using min_le_left (-Y x) (X x)
  rw [w,zero_sub,← recover_w]
  apply le_neg.mpr
  apply max_le <;> linarith [min_le_left (-Y x) (X x),min_le_right (-Y x) (X x)]

def Together : Prop := ¬ C ∨ (0 ≤ X x ∧ 0 ≤ X y) ∨ (0 ≤ Y x ∧ 0 ≤ Y y)

theorem local_dist (t : Together x y) : dist x y = max |X x-X y| |Y x-Y y| := by
  let d := max |X x-X y| |Y x-Y y|
  have a : |X x-X y| ≤ d := le_max_left _ _
  have b : |Y x-Y y| ≤ d := le_max_right _ _
  have a' : abs (-X x - -X y) ≤ d := by rw [neg_sub_neg,abs_sub_comm]; exact a
  have b' : abs (-Y x - -Y y) ≤ d := by rw [neg_sub_neg,abs_sub_comm]; exact b
  have lo {p q r s : ℝ} (h : |p-q| ≤ d) (k : |r-s| ≤ d) : |min p r - min q s| ≤ d := by
    rw [abs_sub_le_iff] at h k ⊢
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  refine le_antisymm ((x.dist_le_signed y ((abs_nonneg _).trans a)).mpr ?_) ?_
  · intro i
    cases i with
    | east => rw [signed_e,signed_e]; exact a
    | north => rw [signed_n,signed_n]; exact b
    | west =>
      by_cases c : C
      · rcases Or.resolve_left t (not_not.mpr c) with h|h
        · rw [sign_w' _ c h.1,sign_w' _ c h.2]; exact lo a' b
        rw [sign_w _ (.inr h.1),sign_w _ (.inr h.2)]; exact a'
      rw [sign_w _ (.inl c),sign_w _ (.inl c)]; exact a'
    | south =>
      by_cases c : C
      · rcases Or.resolve_left t (not_not.mpr c) with h|h
        · rw [sign_s _ (.inr h.1),sign_s _ (.inr h.2)]; exact b'
        rw [sign_s' _ c h.1,sign_s' _ c h.2]; exact lo b' a
      rw [sign_s _ (.inl c),sign_s _ (.inl c)]; exact b'
  rw [← signed_e,← signed_e,← signed_n,← signed_n]
  exact max_le (x.signed_dist y _) (x.signed_dist y _)

theorem local_avg (t : Together x y) :
    X (x.mid y) = (X x + X y)/2 ∧ Y (x.mid y) = (Y x + Y y)/2 := by
  have aux (a : ℝ) : max 0 a - max 0 (-a) = a := by
    simp only [max_def]; split_ifs <;> linarith
  constructor
  · change (x.mid y).val east - (x.mid y).val west = _
    rw [FlagCone.mid_val,signed_e,signed_e]
    by_cases ne : 0 ≤ X x ∧ 0 ≤ X y
    · rw [FlagCone.mid_zero _ _ _ (by rw [← recover_w,max_eq_left (neg_nonpos.mpr ne.1)])
          (by rw [← recover_w,max_eq_left (neg_nonpos.mpr ne.2)]),sub_zero,max_eq_right]
      linarith [ne.1,ne.2]
    have s : ¬ C ∨ (0 ≤ Y x ∧ 0 ≤ Y y) := Or.imp_right (fun h => h.resolve_left ne) t
    rw [FlagCone.mid_val,sign_w x (s.imp_right And.left),sign_w y (s.imp_right And.right),
      show (-X x + -X y)/2 = -((X x+X y)/2) by ring,aux]
  change (x.mid y).val north - (x.mid y).val south = _
  rw [FlagCone.mid_val,signed_n,signed_n]
  by_cases ne : 0 ≤ Y x ∧ 0 ≤ Y y
  · rw [FlagCone.mid_zero _ _ _ (by rw [← recover_s,max_eq_left (neg_nonpos.mpr ne.1)])
        (by rw [← recover_s,max_eq_left (neg_nonpos.mpr ne.2)]),sub_zero,max_eq_right]
    linarith [ne.1,ne.2]
  have s : ¬ C ∨ (0 ≤ X x ∧ 0 ≤ X y) := Or.imp_right (fun h => h.resolve_right ne) t
  rw [FlagCone.mid_val,sign_s x (s.imp_right And.left),sign_s y (s.imp_right And.right),
    show (-Y x + -Y y)/2 = -((Y x+Y y)/2) by ring,aux]
end Teichmuller.Hubbard.Wedge
