/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.SideIntersection
public import Schoenflies.SimpleArc

@[expose] public section
open HyperbolicSurface.Representatives Surface.Curves
/-! # Simple detours along one side of a Jordan curve

Cover a connected boundary set by small neighbourhoods with connected
one-sided portions. A chain of overlaps along the boundary induces a
chain of overlaps in the open side. In a plane chart the resulting
open connected set admits polygonal arcs.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Separation
open Pants

variable {D K N : Set Y} {p : Y}

/-- Shrink a neighbourhood of a preconnected boundary set so that
its intersection with the specified open side is preconnected. -/
theorem side_neighbourhood (hd : Nonempty (D ≃ₜ Circle)) (hp : p ∈ Dᶜ)
    (hc : IsPreconnected K) (kd : K ⊆ D) (on' : IsOpen N) (kn : K ⊆ N) :
    ∃ W : Set Y, IsOpen W ∧ K ⊆ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ side D p) := by
  choose V op mem sub conn using fun i : K =>
    (side_local_connected hd hp on' (x:=i.val) ⟨kd i.property,kn i.property⟩).2
  let A (i : K) : Set K := Subtype.val ⁻¹' V i
  have oa (i : K) : IsOpen (A i) := (op i).preimage continuous_subtypeVal
  have all : (⋃ i, A i) = univ := eq_univ_of_forall fun i => mem_iUnion_of_mem i (mem i)
  have ac : IsPreconnected (⋃ i, A i) := by
    let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hc
    rw [all]
    exact isPreconnected_univ
  have overlap : (fun i j : K => (A i ∩ A j).Nonempty) ≤
      (fun i j : K => ((side D p ∩ V i) ∩ (side D p ∩ V j)).Nonempty) := by
    rintro i j ⟨z,zi,zj⟩
    have cl := (side_local_connected hd hp ((op i).inter (op j)) (x:=z.val)
      ⟨kd z.property,zi,zj⟩).1
    obtain ⟨w,_,ws,wi,wj⟩ := mem_closure_iff.mp cl _ isOpen_univ (mem_univ _)
    exact ⟨w,⟨ws,wi⟩,ws,wj⟩
  refine ⟨⋃ i, V i,isOpen_iUnion op,fun z hz => mem_iUnion_of_mem (⟨z,hz⟩ : K) (mem _),
    iUnion_subset sub,?_⟩
  rw [inter_comm,inter_iUnion]
  apply IsPreconnected.iUnion_of_reflTransGen conn
  intro i j
  exact (Relation.TransGen.mono overlap i j
    (ac.transGen_of_iUnion oa i j ⟨i,mem i⟩ ⟨j,mem j⟩)).to_reflTransGen

/-- A connected open set inside a Jordan domain admits an injective
path between any two distinct points. -/
theorem side_simple_arc (hd : Nonempty (D ≃ₜ Circle)) (hp : p ∈ Dᶜ)
    (op : IsOpen N) (conn : IsPreconnected N) (sub : N ⊆ side D p)
    {x y : Y} (hx : x ∈ N) (hy : y ∈ N) (ne : x ≠ y) :
    ∃ α : I → Y, Continuous α ∧ Injective α ∧ α 0 = x ∧ α 1 = y ∧ range α ⊆ N := by
  obtain ⟨j,cj,oj,ij,ball,_⟩ := side_disk_chart hd hp
  let u : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let k := j ∘ u.symm
  have ck : Continuous k := cj.comp u.symm.continuous
  have ik : Injective k := ij.comp u.symm.injective
  have ok : IsOpenMap k := oj.comp u.symm.isOpenMap
  have nk : N ⊆ range k := by
    unfold k
    rw [Set.range_comp,u.symm.surjective.range_eq,image_univ]
    exact sub.trans (by rw [← ball]; exact image_subset_range _ _)
  obtain ⟨a,rfl⟩ := nk hx
  obtain ⟨b,rfl⟩ := nk hy
  obtain ⟨A,subA,_,f,cf,fi,img,f0,f1⟩ := Schoenflies.exists_simple_arc_of_isPreconnected
    (op.preimage ck) (conn.preimage_of_isOpenMap ik ok nk)
    (show a ∈ k ⁻¹' N from hx) (show b ∈ k ⁻¹' N from hy) (fun h => ne (congrArg k h))
  refine ⟨k ∘ Set.domRestrict unitInterval f,ck.comp cf.domRestrict,ik.comp fi.injective,
    congrArg k f0,congrArg k f1,?_⟩
  rintro _ ⟨t,rfl⟩
  exact subA (img ▸ mem_image_of_mem f t.property)

/-- Nearby points on the prescribed side of a preconnected boundary
set can be joined by a simple arc in the given neighbourhood. -/
theorem side_detour (hd : Nonempty (D ≃ₜ Circle)) (hp : p ∈ Dᶜ)
    (hc : IsPreconnected K) (kd : K ⊆ D) (on' : IsOpen N) (kn : K ⊆ N) :
    ∃ W : Set Y, IsOpen W ∧ K ⊆ W ∧ W ⊆ N ∧
      ∀ x ∈ W ∩ side D p, ∀ y ∈ W ∩ side D p, x ≠ y →
        ∃ α : I → Y, Continuous α ∧ Injective α ∧ α 0 = x ∧ α 1 = y ∧
          range α ⊆ N ∩ side D p := by
  obtain ⟨W,ow,kw,wn,cw⟩ := side_neighbourhood hd hp hc kd on' kn
  refine ⟨W,ow,kw,wn,?_⟩
  intro x hx y hy ne
  obtain ⟨α,c,i,l,r,s⟩ := side_simple_arc hd hp (ow.inter (open_side_of_circle hd p))
    cw inter_subset_right hx hy ne
  exact ⟨α,c,i,l,r,s.trans (inter_subset_inter wn Subset.rfl)⟩

/-- Trim an arc from the last meeting on the left to the next meeting
on the right. All intermediate points miss the closed set. -/
theorem trim_detour {f : I → Y} {C L R : Set Y} (cf : Continuous f) (fi : Injective f)
    (cc : IsClosed C) (ol : IsOpen L) (or' : IsOpen R) (dis : Disjoint L R)
    (l : f 0 ∈ C ∩ L) (r : f 1 ∈ C ∩ R) (sub : range f ∩ C ⊆ L ∪ R) :
    ∃ β : I → Y, Continuous β ∧ Injective β ∧ β 0 ∈ C ∩ L ∧ β 1 ∈ C ∩ R ∧
      range β ⊆ range f ∧ ∀ t : I, 0 < t.val → t.val < 1 → β t ∉ C := by
  have ca := ((cc.inter or'.isClosed_compl).preimage cf).isCompact
  obtain ⟨a,ha,ma⟩ := ca.exists_isGreatest ⟨0,l.1,disjoint_left.mp dis l.2⟩
  have al : f a ∈ L := (sub ⟨mem_range_self _,ha.1⟩).resolve_right ha.2
  have cb := (((cc.inter ol.isClosed_compl).preimage cf).inter (isClosed_Ici (a:=a))).isCompact
  obtain ⟨b,⟨hb,ab⟩,mb⟩ := cb.exists_isLeast
    ⟨1,⟨r.1,disjoint_right.mp dis r.2⟩,a.property.2⟩
  have br : f b ∈ R := (sub ⟨mem_range_self _,hb.1⟩).resolve_left hb.2
  have lt : a < b := lt_of_le_of_ne ab (fun h => hb.2 (h ▸ al))
  have mono : StrictMono (Set.Icc.convexComb a b) := by
    intro s t h
    change (1 - s.val) * a.val + s.val * b.val < (1 - t.val) * a.val + t.val * b.val
    nlinarith only [mul_pos (sub_pos.mpr (show s.val < t.val from h))
      (sub_pos.mpr (show a.val < b.val from lt))]
  refine ⟨f ∘ Set.Icc.convexComb a b,cf.comp (Set.Icc.continuous_convexComb a b),
    fi.comp mono.injective,?_,?_,Set.range_comp_subset_range _ _,?_⟩
  · simpa using (show f a ∈ C ∩ L from ⟨ha.1,al⟩)
  · simpa using (show f b ∈ C ∩ R from ⟨hb.1,br⟩)
  intro t h ht bad
  have at' : a < Set.Icc.convexComb a b t := by simpa using mono (show (0:I) < t from h)
  have tb : Set.Icc.convexComb a b t < b := by simpa using mono (show t < (1:I) from ht)
  have inR : f (Set.Icc.convexComb a b t) ∈ R := by
    by_contra no
    exact at'.not_ge (ma ⟨bad,no⟩)
  exact tb.not_ge (mb ⟨⟨bad,disjoint_right.mp dis inR⟩,at'.le⟩)

end Surface.Separation
end

