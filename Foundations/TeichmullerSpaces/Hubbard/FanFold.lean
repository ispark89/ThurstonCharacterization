/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FanAtlas
public import Foundations.TeichmullerSpaces.Hubbard.FlagQuadrants
public import Foundations.TeichmullerSpaces.Hubbard.FanCover

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat RiemannSurface.Flat.ConeFan
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
namespace Fan
variable {m : ℕ} {K : ℝ}
open FlagCone

theorem cross (i : Axis m) : conflict (i-1) (i+1) := by
  let j := i-1
  have e : j+1 = i := sub_add_cancel i 1
  change conflict j (i+1)
  rw [← e]
  exact ⟨(two_ne j).symm,(next_ne (j+1)).symm,three_ne j⟩

theorem prev_ne (i : Axis m) : i-1 ≠ i := by
  intro e
  exact next_ne i (by simpa only [e] using sub_add_cancel i (1:Axis m))

theorem valid (i : Axis m) : Compatible conflict i (i+1) := fun _ _ => ok

theorem valid_prev (i : Axis m) : Compatible conflict (i-1) i := by
  have h := valid (i-1); rw [show i-1+1=i from sub_add_cancel i 1] at h; exact h

theorem even_flip (i : Axis m) : Even (i+1 : Axis m).val ↔ ¬ Even i.val := by
  by_cases h : i.val+1 < 2*(m+2)
  · rw [Fin.val_add_one_of_lt' h]; rw [Nat.even_iff,Nat.even_iff]; omega
  have hi : (1 : Axis m).val = 1 := by simp; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add,hi,show i.val+1 = 2*(m+2) by omega,Nat.mod_self]
  rw [Nat.even_iff,Nat.even_iff]; omega

theorem prev_parity (i : Axis m) : Even (i-1 : Axis m).val ↔ ¬ Even i.val := by
  have h := even_flip (i-1)
  rw [sub_add_cancel] at h
  tauto

theorem weight_prev (i : Axis m) : weight K (i-1) = weight K (i+1) := by
  simp only [weight,prev_parity,even_flip]

def fold (K : ℝ) (i : Axis m) (w : ℂ) : Model m :=
  if 0 ≤ w.im then faceVec K i w else faceVec K (i-1) (I*w)

theorem face_on (K : ℝ) (i : Axis m) (w : ℂ) : (faceVec K i w).OnFace i (i+1) := by
  intro k a b; simp [faceVec,vector,a,b]

theorem fold_out (K : ℝ) (i : Axis m) (w : ℂ) (j : Axis m)
    (a : j ≠ i) (b : j ≠ i+1) (c : j ≠ i-1) : (fold K i w).val j = 0 := by
  unfold fold
  split
  · exact face_on K i w _ a b
  exact face_on K _ _ _ c (by simpa only [sub_add_cancel])

theorem fold_signed (kp : 0 < K) (i : Axis m) {z : ℂ} (zr : 0 ≤ z.re) :
    (fold K i z).signed i = weight K i*z.re ∧
    (fold K i z).signed (i+1) = weight K (i+1)*z.im ∧
    (fold K i z).signed (i-1) = -(weight K (i+1)*z.im) := by
  unfold fold
  split
  next h =>
    have on := face_on K i z
    have op : (faceVec K i z).OnFace (i+1) i := fun k a b => on k b a
    rw [signed_face _ (valid i) on (.inl rfl),signed_face _ (valid i) on (.inr rfl),
      signed_opposite _ (valid i).sym (valid_prev i).sym (.inr (cross i)) op,
      vec_re kp _ zr,vec_im kp _ h]
    trivial
  next h =>
    have on : (faceVec K (i-1) (I*z)).OnFace (i-1) i := by
      have h := face_on K (i-1) (I*z); rw [show i-1+1=i from sub_add_cancel i 1] at h; exact h
    have r := vec_re kp (i-1) (w := I*z) (by simp; linarith)
    have a := vec_im kp (i-1) (w := I*z) (by simp [zr])
    rw [sub_add_cancel] at a
    rw [signed_face _ (valid_prev i) on (.inr rfl),signed_face _ (valid_prev i) on (.inl rfl),
      signed_opposite _ (valid_prev i) (valid i) (.inl (cross i)) on,a,r,weight_prev]
    simp
theorem fold_mid (kp : 0 < K) (i : Axis m) {u v : ℂ} (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    mid (fold K i u) (fold K i v) = fold K i ((u+v)/2) := by
  have hp : 0 ≤ ((u+v)/2).re := by simp; positivity
  obtain ⟨a,b,c⟩ := fold_signed kp i hu
  obtain ⟨d,e,f⟩ := fold_signed kp i hv
  obtain ⟨g,h,j⟩ := fold_signed kp i hp
  apply FlagCone.ext; funext k
  by_cases k₀ : k = i
  · subst k
    rw [mid_val,← recover _ i,a,d,g]; congr 1; simp; ring
  by_cases k₁ : k = i+1
  · subst k
    rw [mid_val,← recover _ (i+1),b,e,h]; congr 1; simp; ring
  by_cases k₂ : k = i-1
  · subst k
    rw [mid_val,← recover _ (i-1),c,f,j]; congr 1; simp; ring
  rw [mid_zero _ _ _ (fold_out K i u k k₀ k₁ k₂) (fold_out K i v k k₀ k₁ k₂),
    fold_out K i _ k k₀ k₁ k₂]

theorem fold_dist (kp : 0 < K) (i : Axis m) {u v : ℂ} (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    dist (fold K i u) (fold K i v) =
    max (weight K i * |u.re-v.re|) (weight K (i+1) * |u.im-v.im|) := by
  have neg (w : ℂ) (r : 0 ≤ w.re) (n : ¬0 ≤ w.im) :
      (fold K i w).OnFace (i-1) i ∧ (fold K i w).val (i-1) = -(weight K (i+1) * w.im) ∧
      (fold K i w).val i = weight K i * w.re := by
    rw [fold,ite_eq_right n]
    have on := face_on K (i-1) (I*w)
    have hi := vec_im kp (i-1) (w := I*w) (by simp [r])
    rw [show i-1+1=i from sub_add_cancel i 1] at on hi
    exact ⟨on,by rw [vec_re kp _ (by simp; linarith),weight_prev]; simp,by simpa using hi⟩
  have pos (w : ℂ) (r : 0 ≤ w.re) (n : 0 ≤ w.im) :
      (fold K i w).OnFace i (i+1) ∧ (fold K i w).val (i+1) = weight K (i+1) * w.im ∧
      (fold K i w).val i = weight K i * w.re := by
    rw [fold,ite_eq_left n]; exact ⟨face_on _ _ _,vec_im kp _ n,vec_re kp _ r⟩
  have re : |weight K i*u.re-weight K i*v.re| = weight K i * |u.re-v.re| := by
    rw [← mul_sub,abs_mul,abs_of_pos (weight_pos kp i)]
  have im : |weight K (i+1)*u.im-weight K (i+1)*v.im| = weight K (i+1) * |u.im-v.im| := by
    rw [← mul_sub,abs_mul,abs_of_pos (weight_pos kp _)]
  by_cases a : 0 ≤ u.im
  · obtain ⟨i₁,hi,hr⟩ := pos u hu a
    by_cases b : 0 ≤ v.im
    · obtain ⟨i₂,ki,kr⟩ := pos v hv b
      rw [dist_face _ _ (valid i) i₁ i₂,hi,ki,hr,kr,re,im]
    obtain ⟨i₂,ki,kr⟩ := neg v hv b
    rw [dist_comm,dist_adjacent _ _ (valid_prev i) (valid i) (cross i) i₂ i₁,
      hi,ki,hr,kr,abs_sub_comm,re,max_comm,abs_of_nonneg (show 0 ≤ u.im-v.im by linarith)]
    congr 1; ring
  obtain ⟨i₁,hi,hr⟩ := neg u hu a
  by_cases b : 0 ≤ v.im
  · obtain ⟨i₂,ki,kr⟩ := pos v hv b
    rw [dist_adjacent _ _ (valid_prev i) (valid i) (cross i) i₁ i₂,
      hi,ki,hr,kr,re,max_comm,abs_of_nonpos (show u.im-v.im ≤ 0 by linarith)]
    congr 1; ring
  obtain ⟨i₂,ki,kr⟩ := neg v hv b
  rw [dist_face _ _ (valid_prev i) i₁ i₂,hi,ki,hr,kr,re,max_comm,← im]
  congr 1
  rw [neg_sub_neg,abs_sub_comm]
end Fan
end Teichmuller.Hubbard
