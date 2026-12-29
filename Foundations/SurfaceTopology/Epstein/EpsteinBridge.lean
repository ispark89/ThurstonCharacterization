/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinSeam
@[expose] public section
open Surface.Annulus Surface.Disk Surface.Separation
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]
open Thurston.Sphere Pants
variable {C J : Set Y} {p q : Y}
def sleeve (C : Set Y) (p q : Y) := (side C p)ᶜ \ {q}

omit [T2Space S] in
theorem disk_side {v : Y → S} {V : Set Y} (cv : ContinuousOn v V) (iv : InjOn v V)
    (hj : Nonempty (J ≃ₜ Circle)) {r : Y} (hr : r ∈ Jᶜ)
    (sub : side J r ∪ J ⊆ V) : BoundsDisk (v '' J) := by
  obtain ⟨k,ck,_,ik,ball,bd⟩ := side_disk_chart hj hr
  let w (x : UnitDisk) := k x.val
  have mem (x : UnitDisk) : w x ∈ V := by
    apply sub
    rw [← ball,← bd]
    rcases (show dist x.val 0 ≤ 1 from x.property).lt_or_eq with a|a
    · exact Or.inl ⟨_,a,rfl⟩
    · exact Or.inr ⟨_,a,rfl⟩
  have cw : Continuous w := ck.comp continuous_subtypeVal
  refine ⟨⟨v ∘ w,cv.comp_continuous cw mem⟩,fun x y e =>
    Subtype.ext (ik (iv (mem x) (mem y) e)),?_⟩
  change (v ∘ w) '' _ = _
  rw [image_comp,← bd]
  apply congrArg (v '' ·)
  ext a
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨x.val,by rw [Metric.mem_sphere,dist_zero_right]; exact h,rfl⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨⟨x,Metric.sphere_subset_closedBall h⟩,by change ‖x‖ = 1; simpa only [Metric.mem_sphere,dist_zero_right] using h,rfl⟩

omit [T2Space S] in
theorem outer_of_essential {v : Y → S} (cv : ContinuousOn v (sleeve C p q))
    (iv : InjOn v (sleeve C p q)) (hc : Nonempty (C ≃ₜ Circle))
    (hj : Nonempty (J ≃ₜ Circle)) (hp : p ∈ Cᶜ) (hq : q ∈ Cᶜ)
    (sub : J ⊆ sleeve C p q) (dis : Disjoint J C)
    (ess : ¬ BoundsDisk (v '' J)) :
    OuterSides {q,p} J C q p := by
  have av : Disjoint (side C p) J := disjoint_right.mpr fun _ h => (sub h).1
  have qj : q ∈ Jᶜ := fun h => (sub h).2 rfl
  have pj : p ∈ Jᶜ := disjoint_left.mp av (mem_connectedComponentIn hp)
  obtain ⟨inc,cc⟩ := outside_of_circle hc dis.symm hp av
  have sep : q ∉ side J p := by
    intro a
    obtain ⟨x,hx,y,hy,ne⟩ := separation_of_sphere (Homeomorph.refl _) ∅ J hj (disjoint_empty _)
    change y ∉ side J x at ne
    have ex : ∃ r ∈ Jᶜ, r ∉ side J p := by
      by_contra! all
      exact ne (by unfold side; rw [← connectedComponentIn_eq (all x hx)]; exact all y hy)
    obtain ⟨r,hr,n⟩ := ex
    apply ess
    apply disk_side cv iv hj hr
    apply union_subset _ sub
    intro z hz
    have no : z ∉ side J p := fun h => n ((same hz h) ▸ mem_connectedComponentIn hr)
    exact ⟨fun m => no (inc m),fun e => no ((show z = q from e).symm ▸ a)⟩
  have away : Disjoint (side J q) (side J p) :=
    disjoint_left.mpr fun _ a b => sep ((same a b) ▸ mem_connectedComponentIn qj)
  exact ⟨by simp,by simp,away.mono_right inc,away.mono_right cc,av,by
    rintro z (rfl|e)
    · exact Or.inl (mem_connectedComponentIn qj)
    · exact Or.inr ((show z = p from e).symm ▸ mem_connectedComponentIn hp)⟩

omit [T2Space S] in
theorem bridge_annulus {v : Y → S} (cv : ContinuousOn v (sleeve C p q))
    (iv : InjOn v (sleeve C p q)) (hc : Nonempty (C ≃ₜ Circle))
    (hj : Nonempty (J ≃ₜ Circle)) (hp : p ∈ Cᶜ) (hq : q ∈ Cᶜ)
    (sub : J ⊆ sleeve C p q) (dis : Disjoint J C)
    (ess : ¬ BoundsDisk (v '' J)) :
    ∃ B : Cut S, B.level 0 = v '' J ∧ B.level 1 = v '' C ∧ range B.b ⊆ v '' sleeve C p q := by
  have sides := outer_of_essential cv iv hc hj hp hq sub dis ess
  have qj : q ∈ Jᶜ := fun h => (sub h).2 rfl
  have pj : p ∈ Jᶜ := fun h => (sub h).1 (mem_connectedComponentIn hp)
  obtain ⟨e,l,r⟩ := sides.annulus_of_circles hj hc
    (disjoint_right.mpr (by rintro x (rfl|h); exact qj; exact (show x = p from h).symm ▸ pj))
    (disjoint_right.mpr (by rintro x (rfl|h); exact hq; exact (show x = p from h).symm ▸ hp)) dis
  let w (a : Circle × I) := (e a).val
  have m (a) : w a ∈ sleeve C p q := by
    have h : w a ∉ side J q ∪ side C p := (e a).property
    exact ⟨fun x => h (Or.inr x),fun x => h (Or.inl ((show w a = q from x).symm ▸
      mem_connectedComponentIn qj))⟩
  have cw : Continuous w := continuous_subtypeVal.comp e.continuous
  refine ⟨⟨⟨v ∘ w,cv.comp_continuous cw m⟩,fun x y a =>
    e.injective (Subtype.ext (iv (m x) (m y) a))⟩,?_,?_,?_⟩
  · exact (range_comp v (fun z : Circle => w (z,0))).trans (congrArg (v '' ·) l.symm)
  · exact (range_comp v (fun z : Circle => w (z,1))).trans (congrArg (v '' ·) r.symm)
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,m x,rfl⟩
end Surface.Epstein
end
#print axioms Surface.Epstein.bridge_annulus
