/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinAutoCollar

/-! # From compatible germs of sides to a bicollar -/

@[expose] public section
open Surface.Annulus
open Set Function Topology Surface Thurston Filter
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S]

structure GoodSide (C U A B : Set S) : Prop where
  op : IsOpen U
  oa : IsOpen A
  ob : IsOpen B
  dis : Disjoint A B
  cover : A ∪ B = U \ C
  fa : C ∩ U ⊆ frontier A
  fb : C ∩ U ⊆ frontier B

/-- Shrink finitely many local rectangles until the agreement of side
labels on germs becomes genuine agreement on their overlaps. -/
theorem bicollar_of_compatible [T2Space S] [ChartedSpace Plane S] {C : Set S}
    (j : Jordan C) (U A B : C → Set S)
    (h : ∀ i, GoodSide C (U i) (A i) (B i)) (m : ∀ i, i.val ∈ U i)
    (agree : ∀ i k, ∀ x ∈ C ∩ (U i ∩ U k), ∀ᶠ y in 𝓝 x, y ∈ A i ↔ y ∈ A k) :
    Bicollar C := by
  let := ChartedSpace.locallyCompactSpace Plane S
  choose K n cl sub using fun i => exists_mem_nhds_isClosed_subset ((h i).op.mem_nhds (m i))
  have compact := isCompact_iff_compactSpace.mpr j.some.symm.compactSpace
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover (fun i => interior (K i))
    (fun _ => isOpen_interior) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (n ⟨x,hx⟩)⟩)
  let E := {y | ∀ i ∈ s, ∀ k ∈ s, y ∈ K i → y ∈ K k → (y ∈ A i ↔ y ∈ A k)}
  have ec : C ⊆ interior E := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ∀ k ∈ s, y ∈ K i → y ∈ K k → (y ∈ A i ↔ y ∈ A k)
    refine (eventually_all_finset s).mpr fun i _ => (eventually_all_finset s).mpr fun k _ => ?_
    by_cases e : x ∈ K i ∩ K k
    · filter_upwards [agree i k x ⟨hx,sub i e.1,sub k e.2⟩] with y hy
      exact fun _ _ => hy
    filter_upwards [((cl i).inter (cl k)).isOpen_compl.mem_nhds e] with y hy
    exact fun l r => (hy ⟨l,r⟩).elim
  let W i := interior E ∩ interior (K i)
  have w (i) : IsOpen (W i) := isOpen_interior.inter isOpen_interior
  have wu (i) : W i ⊆ U i := fun _ e => sub i (interior_subset e.2)
  let V := ⋃ i ∈ s, W i
  have cv : C ⊆ V := by
    intro x hx
    obtain ⟨i,hi,k⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨i,hi,ec hx,k⟩
  let part (P : C → Set S) := ⋃ i ∈ s, W i ∩ P i
  have po {P : C → Set S} (op : ∀ i, IsOpen (P i)) : IsOpen (part P) :=
    isOpen_biUnion fun i _ => (w i).inter (op i)
  have dis : Disjoint (part A) (part B) := by
    refine disjoint_left.mpr fun y a b => ?_
    obtain ⟨i,hi,wi,ai⟩ := mem_iUnion₂.mp a
    obtain ⟨k,hk,wk,bk⟩ := mem_iUnion₂.mp b
    have e : y ∈ E := interior_subset wi.1
    exact disjoint_left.mp (h k).dis
      ((e i hi k hk (interior_subset wi.2) (interior_subset wk.2)).mp ai) bk
  have cov : part A ∪ part B = V \ C := by
    ext y
    constructor
    · rintro (l|r)
      · obtain ⟨i,hi,wi,ai⟩ := mem_iUnion₂.mp l
        exact ⟨mem_iUnion₂.mpr ⟨i,hi,wi⟩,((h i).cover.subset (Or.inl ai)).2⟩
      obtain ⟨i,hi,wi,bi⟩ := mem_iUnion₂.mp r
      exact ⟨mem_iUnion₂.mpr ⟨i,hi,wi⟩,((h i).cover.subset (Or.inr bi)).2⟩
    · rintro ⟨v,nc⟩
      obtain ⟨i,hi,wi⟩ := mem_iUnion₂.mp v
      rcases (h i).cover.symm.subset ⟨wu i wi,nc⟩ with a|b
      · exact Or.inl (mem_iUnion₂.mpr ⟨i,hi,wi,a⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,wi,b⟩)
  have front {P : C → Set S} (subP : part P ⊆ V \ C)
      (fr : ∀ i, C ∩ U i ⊆ frontier (P i)) : C ⊆ frontier (part P) := by
    intro x hx
    obtain ⟨i,hi,wi⟩ := mem_iUnion₂.mp (cv hx)
    refine ⟨mem_closure_iff.mpr ?_,fun p => (subP (interior_subset p)).2 hx⟩
    intro O o k
    obtain ⟨y,⟨oy,wy⟩,py⟩ := mem_closure_iff.mp
      (frontier_subset_closure (fr i ⟨hx,wu i wi⟩)) _ (o.inter (w i)) ⟨k,wi⟩
    exact ⟨y,oy,mem_iUnion₂.mpr ⟨i,hi,wy,py⟩⟩
  exact bicollar_of_sides j (isOpen_biUnion fun i _ => w i) cv
    (po (fun i => (h i).oa)) (po (fun i => (h i).ob)) dis cov
    (front (subset_union_left.trans cov.subset) (fun i => (h i).fa))
    (front (subset_union_right.trans cov.subset) (fun i => (h i).fb))

end Surface.Epstein
end
#print axioms Surface.Epstein.bicollar_of_compatible

