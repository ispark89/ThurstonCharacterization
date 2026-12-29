/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FanVectors
public import Foundations.TeichmullerSpaces.Hubbard.FlagQuadrants

@[expose] public section
open Set Filter Topology Complex RiemannSurface.Flat.ConeFan
noncomputable section
namespace Teichmuller.Hubbard.Fan
variable {m : ℕ} {K r : ℝ}

theorem three_ne (i : Axis m) : i+1+1+1 ≠ i := by
  intro e
  have h := add_left_cancel (show i+(1+1+1) = i+0 by rw [← add_assoc,← add_assoc,e,add_zero])
  have a : (1 : Axis m).val = 1 := by simp; exact Nat.mod_eq_of_lt (by omega)
  have b : (1+1 : Axis m).val = 2 := by rw [Fin.val_add,a]; exact Nat.mod_eq_of_lt (by omega)
  have c : (1+1+1 : Axis m).val = 3 := by rw [Fin.val_add,b,a]; exact Nat.mod_eq_of_lt (by omega)
  rw [h] at c; contradiction

theorem face_support (x : Model m) : ∃ i, x.OnFace i (i+1) := by
  have step (i j : Axis m) (a : x.val i ≠ 0) (b : x.val j ≠ 0) (e : i ≠ j) :
      i+1 = j ∨ j+1 = i := by
    by_contra bad
    exact (x.flag i j ⟨e,(not_or.mp bad).1,(not_or.mp bad).2⟩).elim a b
  by_cases h : ∃ i, x.val i ≠ 0 ∧ x.val (i+1) ≠ 0
  · obtain ⟨i,a,b⟩ := h
    refine ⟨i,?_⟩
    intro k p q
    by_contra c
    have e := (step k i c a p).resolve_right (Ne.symm q)
    have t := (step k (i+1) c b q).resolve_left (by rw [e]; exact Ne.symm (next_ne i))
    exact three_ne i (by rw [t,e])
  by_cases g : ∃ i, x.val i ≠ 0
  · obtain ⟨i,a⟩ := g
    refine ⟨i,?_⟩
    intro k p q
    by_contra c
    have e := (step k i c a p).resolve_right (Ne.symm q)
    exact h ⟨k,c,by rwa [e]⟩
  push Not at g
  exact ⟨0,fun i _ _ => g i⟩

theorem cover_vec (kp : 0 < K) (rp : 0 < r) :
    (⋃ i : Axis m, faceVec K i '' square r) ∈ 𝓝 (faceVec K (0 : Axis m) 0) := by
  let b := min 1 (1/K)
  have bp : 0 < b := lt_min one_pos (by positivity)
  refine Metric.mem_nhds_iff.mpr ⟨b*r,mul_pos bp rp,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := face_support x
  let v := fun j => x.val j / weight K j
  have bound (j) : v j ∈ Icc 0 r := by
    have z : (faceVec K (0:Axis m) 0).val j = 0 := by
      simp [faceVec,vector]
    have h := (x.val_dist (faceVec K 0 0) j).trans (Metric.mem_ball.mp hx).le
    rw [z,sub_zero,abs_of_nonneg (x.nonneg _)] at h
    have l : b ≤ weight K j := by unfold weight; split; exact min_le_left _ _; exact min_le_right _ _
    exact ⟨div_nonneg (x.nonneg _) (weight_pos kp j).le,(div_le_iff₀ (weight_pos kp j)).mpr
      (h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left l rp.le))⟩
  refine mem_iUnion.mpr ⟨i,xy (v i) (v (i+1)),?_,?_⟩
  · simpa [square,xy] using And.intro (bound i) (bound (i+1))
  ext j
  have e (k) : weight K k * v k = x.val k := mul_div_cancel₀ _ (weight_pos kp k).ne'
  simp only [faceVec,vector,xy,add_re,add_im,ofReal_re,ofReal_im,mul_I_re,mul_I_im,
    neg_zero,add_zero,zero_add,e,max_eq_right (x.nonneg _)]
  split_ifs with a b
  · rw [a]
  · rw [b]
  exact (hi j a b).symm
end Teichmuller.Hubbard.Fan
