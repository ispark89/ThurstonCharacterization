/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinSymmetry
@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.ModTwo
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {f g : ℝ → S}
open Metric
def line (x y : UnitDisk) (s : I) : UnitDisk :=
  ⟨(1-s.val) • x.val + s.val • y.val,(convex_closedBall (0:ℂ) 1) x.property y.property
    (sub_nonneg.mpr s.property.2) s.property.1 (by ring)⟩
@[simp] theorem line0 (x y : UnitDisk) : line x y 0 = x := by
  apply Subtype.ext; simp [line]
@[simp] theorem line1 (x y : UnitDisk) : line x y 1 = y := by
  apply Subtype.ext; simp [line]

def splitTile (γ : C(I,UnitDisk)) (m : I) : Tile UnitDisk :=
  let A : ContinuousMap.Homotopy γ (ContinuousMap.const I (γ m)) :=
    { toFun := fun a => γ (Icc.convexComb a.2 m a.1)
      continuous_toFun := γ.continuous.comp (by unfold Icc.convexComb; fun_prop)
      map_zero_left := by simp
      map_one_left := by simp }
  let B : ContinuousMap.Homotopy (ContinuousMap.const I (γ m)) (ContinuousMap.const I (γ 0)) :=
    { toFun := fun a => line (γ m) (γ 0) a.1
      continuous_toFun := by unfold line; fun_prop
      map_zero_left := by simp
      map_one_left := by simp }
  ⟨fun a => (A.trans B) (a.2,a.1),(A.trans B).continuous.comp continuous_swap⟩

theorem split_values (γ : C(I,UnitDisk)) (m : I) :
    (∀ t, splitTile γ m (t,0) = γ t) ∧
    (∀ t, splitTile γ m (t,1) = γ 0) ∧
    ∀ x t, (∃ r : I, splitTile γ m (x,t) = γ (Icc.convexComb x m r)) ∨
      ∃ r, splitTile γ m (x,t) = line (γ m) (γ 0) r := by
  unfold splitTile
  refine ⟨fun t => ?_,fun t => ?_,fun x t => ?_⟩
  · simp
  · simp
  · simp only [ContinuousMap.coe_mk,ContinuousMap.Homotopy.trans_apply]
    split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩

/-- Move an entire loop toward the missing pole without reaching it. -/
theorem radial_tile (p : UnitDisk) (a : C(I,UnitDisk)) (closed : a 0 = a 1)
    (miss : ∀ t, a t ≠ p) {U : Set UnitDisk} (op : IsOpen U) (hp : p ∈ U) :
    ∃ H : Tile UnitDisk, (∀ t, H (1,t) = a t) ∧ (∀ t, H (0,t) ∈ U) ∧
      (∀ t, H (t,0) = H (t,1)) ∧ (∀ z, H z ≠ p) ∧
      ∀ z, ∃ s, H z = line p (a z.2) s := by
  let F (z : I × I) := line p (a z.2) z.1
  have cf : Continuous F := by unfold F line; fun_prop
  obtain ⟨V,W,ov,_,h0,all,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=(0:I))) (isCompact_univ (X:=I)) (op.preimage cf)
    (by rintro ⟨s,t⟩ ⟨h,_⟩; change s = 0 at h; subst s; simpa [F] using hp)
  obtain ⟨δ,d,sm⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (h0 (mem_singleton _)))
  let r : I := ⟨min (δ/2) 1,by positivity, min_le_right _ _⟩
  have rp : 0 < r.val := by unfold r; dsimp; positivity
  have rv : r ∈ V := by
    apply sm
    rw [mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |r.val - 0| < δ
    rw [sub_zero,abs_of_pos rp]
    exact (min_le_left _ _).trans_lt (by linarith)
  let R := Icc.convexComb r (1:I)
  refine ⟨⟨fun z => F (R z.1,z.2),cf.comp (by unfold R; fun_prop)⟩,?_,?_,?_,?_,?_⟩
  · intro t; simp [F,R]
  · intro t
    change F (R 0,t) ∈ U
    rw [show R 0 = r by simp [R]]
    exact sub (show (r,t) ∈ V ×ˢ W from ⟨rv,all (mem_univ _)⟩)
  · intro t; simp [F,closed]
  · intro z h
    have pos : 0 < (R z.1).val := rp.trans_le (Icc.le_convexComb (show r ≤ 1 from r.property.2) _)
    have e := congrArg Subtype.val h
    change (1-(R z.1).val) • p.val + (R z.1).val • (a z.2).val = p.val at e
    rw [sub_smul,one_smul,sub_add_eq_add_sub] at e
    apply miss z.2
    apply Subtype.ext
    apply smul_right_injective ℂ pos.ne'
    exact add_left_cancel ((sub_eq_iff_eq_add.mp e))
  · exact fun z => ⟨R z.1,rfl⟩
end Surface.Epstein.ModTwo
end
