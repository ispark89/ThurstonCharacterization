/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.SideIntersection
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Collapsing the boundary of a closed Jordan disk

Use the planar coordinates on its open side. Compact subsets of the plane
have closed images in the disk, so the inverse chart extends continuously by
infinity on its entire boundary.
-/
@[expose] public section
open Surface.Separation
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint
noncomputable section
namespace Surface.Epstein
open Surface.Curves
open Pants

theorem crush_open {X : Type} [TopologicalSpace X] [T2Space X]
    {f : ℂ → X} (e : IsOpenEmbedding f) :
    ∃ h : ContinuousMap X Y, (∀ z, h (f z) = OnePoint.some z) ∧
      (∀ x, h x = ∞ ↔ x ∉ range f) ∧
      ∀ x y, h x = h y → x = y ∨ x ∉ range f ∧ y ∉ range f := by
  classical
  let h : X → Y := fun x => if x ∈ range f then OnePoint.some (invFun f x) else ∞
  have he (z : ℂ) : h (f z) = OnePoint.some z := by
    unfold h
    rw [ite_eq_left (mem_range_self (f:=f) z),leftInverse_invFun e.injective z]
  have hi (x : X) : h x = ∞ ↔ x ∉ range f := by
    by_cases hx : x ∈ range f
    · obtain ⟨z,rfl⟩ := hx
      rw [he]
      exact iff_of_false (OnePoint.coe_ne_infty z) (not_not.mpr (mem_range_self z))
    · exact iff_of_true (ite_eq_right hx) hx
  have pre (U : Set Y) (n : ∞ ∉ U) : h ⁻¹' U = f '' (OnePoint.some ⁻¹' U) := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ range f := by
        by_contra no
        exact n ((hi x).mpr no ▸ (show h x ∈ U from hx))
      obtain ⟨z,rfl⟩ := hx'
      rw [mem_preimage,he] at hx
      exact ⟨z,hx,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      rw [mem_preimage,he]
      exact hz
  have ch : Continuous h := by
    apply continuous_def.mpr
    intro U o
    by_cases m : ∞ ∈ U
    · have n : ∞ ∉ Uᶜ := not_not.mpr m
      have c := ((OnePoint.isClosed_iff_of_notMem n).mp o.isClosed_compl).2
      have a := (c.image e.continuous).isClosed
      rwa [← pre Uᶜ n,preimage_compl,isClosed_compl_iff] at a
    · rw [pre U m]
      exact e.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem m).mp o)
  refine ⟨⟨h,ch⟩,he,hi,?_⟩
  intro x y eq
  change h x = h y at eq
  by_cases hx : x ∈ range f
  · have hy : y ∈ range f := by
      by_contra no
      exact (hi x).mp (eq.trans ((hi y).mpr no)) hx
    obtain ⟨z,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := hy
    rw [he,he] at eq
    exact Or.inl (congrArg f (OnePoint.coe_injective eq))
  · exact Or.inr ⟨hx,(hi y).mp (eq.symm.trans ((hi x).mpr hx))⟩

theorem crush_side {C : Set Y} {p : Y} (hc : Nonempty (C ≃ₜ Circle)) (hp : p ∈ Cᶜ) :
    ∃ h : ContinuousMap (↥(side C p ∪ C)) Y, Surjective h ∧
      (∀ x, h x = ∞ ↔ x.val ∈ C) ∧
      ∀ x y, h x = h y → x = y ∨ x.val ∈ C ∧ y.val ∈ C := by
  obtain ⟨k,ck,ok,ik,ball,_⟩ := side_disk_chart hc hp
  let d : ℂ ≃ₜ Metric.ball (0:ℂ) 1 := Homeomorph.unitBall
  let j : ℂ → Y := k ∘ Subtype.val ∘ d
  have ej : IsOpenEmbedding j :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap ck ik ok).comp
      (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp d.isOpenEmbedding)
  have rg : range j = side C p := by
    rw [show j = k ∘ Subtype.val ∘ d from rfl,range_comp,range_comp,
      d.surjective.range_eq,image_univ,Subtype.range_val,ball]
  let K := side C p ∪ C
  have jm (z : ℂ) : j z ∈ K := Or.inl (rg ▸ mem_range_self z)
  let f := codRestrict j K jm
  have r (x : K) : x ∈ range f ↔ x.val ∈ side C p := by
    rw [← rg]
    exact ⟨by rintro ⟨z,rfl⟩; exact mem_range_self z,
      by rintro ⟨z,h⟩; exact ⟨z,Subtype.ext h⟩⟩
  have b (x : K) : x ∉ range f ↔ x.val ∈ C :=
    ⟨fun hx => x.property.resolve_left (fun a => hx ((r x).mpr a)),
      fun hx a => side_sub p C ((r x).mp a) hx⟩
  have ef : IsOpenEmbedding f :=
    ⟨ej.isEmbedding.codRestrict K jm,by
      rw [show range f = Subtype.val ⁻¹' side C p from Set.ext r]
      exact (open_side_of_circle hc p).preimage continuous_subtypeVal⟩
  obtain ⟨h,he,hi,eq⟩ := crush_open ef
  have edge (x : K) : h x = ∞ ↔ x.val ∈ C := (hi x).trans (b x)
  refine ⟨h,?_,edge,fun x y e => (eq x y e).imp_right (fun a => ⟨(b x).mp a.1,(b y).mp a.2⟩)⟩
  refine (OnePoint.forall (p := fun y : Y => ∃ x, h x = y)).mpr ?_
  let z := hc.some.symm 1
  exact ⟨⟨⟨z.val,Or.inr z.property⟩,(edge _).mpr z.property⟩,fun w => ⟨f w,he w⟩⟩

end Surface.Epstein
end
open Surface.Epstein
#print axioms crush_open
#print axioms crush_side
