/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinEnd
public import Foundations.SurfaceTopology.Epstein.EpsteinBridge
public import Foundations.SurfaceTopology.Annulus.AnnulusNeighborhood
public import TeichmullerSpace.Forget

/-! # Ambient isotopy of disk boundaries

Shrink both curves to an intermediate small Jordan curve whenever the disk
interiors intersect. Connectedness then supplies a finite sequence of such
moves. No choice of orientation or parametrization is required. -/
@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Bigon Surface.Disk Surface.Separation
open Set Function Topology Surface Thurston Thurston.Sphere Metric Filter
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
open Pants
variable {S : Type} [TopologicalSpace S] {A B C D : Set S}

/-- Ambient isotopy through homeomorphisms fixed outside a compact set. -/
def CompactIsotopic (A B : Set S) := ∃ K : Set S, IsCompact K ∧ CurveIsotopic Kᶜ A B

theorem CompactIsotopic.symm (h : CompactIsotopic A B) : CompactIsotopic B A := by
  obtain ⟨K,c,i⟩ := h
  exact ⟨K,c,i.symm⟩

theorem CompactIsotopic.trans (h : CompactIsotopic A B) (g : CompactIsotopic B C) :
    CompactIsotopic A C := by
  obtain ⟨K,c,e,i,b⟩ := h
  obtain ⟨L,d,f,j,a⟩ := g
  have u : CurveIsotopic (K ∪ L)ᶜ A B :=
    ⟨e,i.mono (compl_subset_compl.mpr subset_union_left),b⟩
  exact ⟨_,c.union d,u.trans ⟨f,j.mono (compl_subset_compl.mpr subset_union_right),a⟩⟩

theorem CompactIsotopic.isotopic (h : CompactIsotopic A B) : CurveIsotopic ∅ A B := by
  obtain ⟨K,_,e,i,b⟩ := h
  exact ⟨e,i.mono (empty_subset _),b⟩

private theorem nested_annulus {J R : Set Y} {p r : Y} (c : Jordan R) (j : Jordan J)
    (hp : p ∈ Rᶜ) (hr : r ∈ Rᶜ) (sep : r ∉ side R p) (sub : J ⊆ side R p) :
    ∃ (W : Set Y) (e : Circle × I ≃ₜ W),
      W ⊆ closure (side R p) ∧ J = annulusLevel e 0 ∧ R = annulusLevel e 1 := by
  have av : Disjoint (side R r) J :=
    disjoint_left.mpr fun _ a b => sep ((same a (sub b)) ▸ mem_connectedComponentIn hr)
  have apart : Disjoint R J := disjoint_right.mpr fun _ h => side_sub _ _ (sub h)
  have rj : r ∈ Jᶜ := disjoint_left.mp av (mem_connectedComponentIn hr)
  obtain ⟨inc,cc⟩ := outside_of_circle c apart hr av
  obtain ⟨x,hx,y,hy,ne⟩ := separation_of_sphere (Homeomorph.refl _) ∅ J j (disjoint_empty _)
  change y ∉ side J x at ne
  have ex : ∃ q ∈ Jᶜ, q ∉ side J r := by
    by_contra! all
    exact ne (by unfold side; rw [← connectedComponentIn_eq (all x hx)]; exact all y hy)
  obtain ⟨q,hq,nq⟩ := ex
  have rq : q ∈ Rᶜ := fun m => nq (cc m)
  have away : Disjoint (side J q) (side J r) :=
    disjoint_left.mpr fun _ a b => nq ((same a b) ▸ mem_connectedComponentIn hq)
  have sides : OuterSides {q,r} J R q r :=
    ⟨by simp,by simp,away.mono_right inc,away.mono_right cc,av,by
      rintro z (rfl|e)
      · exact Or.inl (mem_connectedComponentIn hq)
      · exact Or.inr ((show z = r from e).symm ▸ mem_connectedComponentIn hr)⟩
  obtain ⟨e,l,b⟩ := sides.annulus_of_circles j c
    (disjoint_right.mpr (by rintro z (rfl|h); exact hq; exact (show z = r from h).symm ▸ rj))
    (disjoint_right.mpr (by rintro z (rfl|h); exact rq; exact (show z = r from h).symm ▸ hr))
    apart.symm
  refine ⟨_,e,?_,l,b⟩
  intro z hz
  rw [closure_eq_self_union_frontier,frontier_jordan_side c hp]
  by_cases h : z ∈ R
  · exact Or.inr h
  apply Or.inl
  by_contra n
  exact (show z ∉ side J q ∪ side R r from hz) (Or.inr (two_of_circle c hp hr h sep n))

variable [T2Space S] [ChartedSpace Plane S]

/-- The annulus between a disk boundary and any Jordan curve inside it
can be taken in the disk. -/
theorem annulus_in_disk {k : C(UnitDisk,S)} (ik : Injective k)
    (c : Jordan D) (sub : D ⊆ interior (range k)) :
    ∃ (W : Set S) (u : Circle × I ≃ₜ W),
      W ⊆ range k ∧ D = annulusLevel u 0 ∧ frontier (range k) = annulusLevel u 1 := by
  let R : Set Y := OnePoint.some '' sphere (0:ℂ) 1
  have rc : Jordan R :=
    ⟨(OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _).symm⟩
  obtain ⟨p,hp,r,hr,n⟩ := separation_of_sphere (Homeomorph.refl _) ∅ R rc (disjoint_empty _)
  obtain ⟨e,he⟩ := closed_jordan_disk rc hp
  let L := closure (side R p)
  have rl : R ⊆ L := (frontier_jordan_side rc hp).symm.subset.trans frontier_subset_closure
  let H : L ≃ₜ range k :=
    e.symm.trans (k.continuous.isClosedEmbedding ik).isEmbedding.toHomeomorph
  let v := Function.extend Subtype.val (Subtype.val ∘ H) (fun _ => k ⟨0,by simp⟩)
  have ev (x : L) : v x.val = (H x).val := Subtype.val_injective.extend_apply _ _ x
  have cv : ContinuousOn v L := by
    rw [continuousOn_iff_continuous_domRestrict,
      show L.domRestrict v = Subtype.val ∘ H from funext ev]
    exact continuous_subtypeVal.comp H.continuous
  have iv : InjOn v L := by
    intro x hx y hy f
    exact congrArg Subtype.val (H.injective (Subtype.ext ((ev ⟨x,hx⟩).symm.trans
      (f.trans (ev ⟨y,hy⟩)))))
  have rim : v '' R = frontier (range k) := by
    have val (z : UnitDisk) : v (e z).val = k z := by
      rw [ev]
      simp only [H,Homeomorph.trans_apply,e.symm_apply_apply]
      rfl
    rw [disk_frontier ik]
    ext x
    constructor
    · rintro ⟨y,b,rfl⟩
      obtain ⟨z,d⟩ := e.surjective ⟨y,rl b⟩
      refine ⟨z,(he z).mp (by rw [d]; exact b),?_⟩
      exact (val z).symm.trans (congrArg v (congrArg Subtype.val d))
    · rintro ⟨z,h,rfl⟩
      exact ⟨_,(he z).mpr h,val z⟩
  let j : D → L := H.symm ∘ Set.inclusion (sub.trans interior_subset)
  have ij : Injective j := H.symm.injective.comp (Set.inclusion_injective _)
  have cj : Continuous j := H.symm.continuous.comp (continuous_inclusion _)
  let J := range (Subtype.val ∘ j)
  let := c.some.symm.compactSpace
  have jc : Jordan J := ⟨((continuous_subtypeVal.comp cj).isClosedEmbedding
    (Subtype.val_injective.comp ij)).isEmbedding.toHomeomorph.symm.trans c.some⟩
  have vj (z : D) : v (j z).val = z.val := by
    rw [ev]
    simp only [j,comp_apply,H.apply_symm_apply]
  have vJ : v '' J = D := by
    ext z
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact (vj x).symm ▸ x.property
    · intro b
      exact ⟨_,⟨⟨z,b⟩,rfl⟩,vj ⟨z,b⟩⟩
  have inside : J ⊆ side R p := by
    rintro _ ⟨z,rfl⟩
    have m : (j z).val ∈ closure (side R p) := (j z).property
    rw [closure_eq_self_union_frontier,frontier_jordan_side rc hp] at m
    exact m.resolve_right fun b =>
      (rim.subset (show z.val ∈ v '' R from ⟨_,b,vj z⟩)).2 (sub z.property)
  obtain ⟨W,E,l,a,b⟩ := nested_annulus rc jc hp hr n inside
  let w (x : Circle × I) := (E x).val
  have m (x) : w x ∈ L := l (E x).property
  have cw : Continuous w := continuous_subtypeVal.comp E.continuous
  have iw : Injective (v ∘ w) := fun x y h =>
    E.injective (Subtype.ext (iv (m x) (m y) h))
  let u := ((cv.comp_continuous cw m).isClosedEmbedding iw).isEmbedding.toHomeomorph
  refine ⟨_,u,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    change v (w x) ∈ range k
    rw [show v (w x) = _ from ev ⟨w x,m x⟩]
    exact (H ⟨w x,m x⟩).property
  · exact (vJ.symm.trans (congrArg (v '' ·) a)).trans
      (range_comp v (fun z : Circle => w (z,0))).symm
  · exact (rim.symm.trans (congrArg (v '' ·) b)).trans
      (range_comp v (fun z : Circle => w (z,1))).symm

theorem compact_isotopic_in_disk {k : C(UnitDisk,S)} (ik : Injective k)
    (c : Jordan D) (sub : D ⊆ interior (range k)) :
    CompactIsotopic D (frontier (range k)) := by
  let := ChartedSpace.locallyCompactSpace Plane S
  obtain ⟨W,e,s,a,b⟩ := annulus_in_disk ik c sub
  obtain ⟨K,kK,inK,_⟩ := exists_compact_between (isCompact_range k.continuous)
    isOpen_univ (subset_univ _)
  rw [a,b]
  obtain ⟨f,i,t⟩ := surface_annulus_boundary_isotopic_general e isOpen_interior.isClosed_compl
    (disjoint_compl_right.mono_left (s.trans inK))
  exact ⟨K,kK,f,i.mono (compl_subset_compl.mpr interior_subset),t⟩

/-- A common interior point suffices, even when the two boundaries meet. -/
theorem compact_isotopic_of_overlap {k l : C(UnitDisk,S)} (ik : Injective k) (il : Injective l)
    {x : S} (a : x ∈ interior (range k)) (b : x ∈ interior (range l)) :
    CompactIsotopic (frontier (range k)) (frontier (range l)) := by
  obtain ⟨U,r,_,s⟩ := round_basis
    (inter_mem (isOpen_interior.mem_nhds a) (isOpen_interior.mem_nhds b))
  exact (compact_isotopic_in_disk ik r.rim
    (frontier_subset_closure.trans (s.trans inter_subset_left))).symm.trans
      (compact_isotopic_in_disk il r.rim
        (frontier_subset_closure.trans (s.trans inter_subset_right)))

variable [ConnectedSpace S]

private theorem disk_near (x : S) : ∃ k : C(UnitDisk,S), Injective k ∧ x ∈ interior (range k) := by
  obtain ⟨U,r,m,_⟩ := round_basis (x := x) (V := univ) univ_mem
  obtain ⟨f,ef,s⟩ := r.chart
  obtain ⟨u⟩ := disk_of_inside r.op r.region.con r.rim r.compact ef s
  refine ⟨⟨Subtype.val ∘ u,continuous_subtypeVal.comp u.continuous⟩,
    Subtype.val_injective.comp u.injective,?_⟩
  change x ∈ interior (range (Subtype.val ∘ u))
  rw [range_comp,u.surjective.range_eq,image_univ,Subtype.range_val,r.regular]
  exact m

/-- Disk boundaries on a connected surface are ambient isotopic, with
compact support. This is a statement about the images as unoriented sets. -/
theorem BoundsDisk.compact_isotopic (a : BoundsDisk A) (b : BoundsDisk B) :
    CompactIsotopic A B := by
  obtain ⟨k,ik,rfl⟩ := a
  obtain ⟨l,il,rfl⟩ := b
  rw [← disk_frontier ik,← disk_frontier il]
  choose d hd m using (disk_near (S := S))
  have all (x y : S) : CompactIsotopic (frontier (range (d x))) (frontier (range (d y))) := by
    refine isPreconnected_univ.induction₂ (fun z t : S =>
      CompactIsotopic (frontier (range (d z))) (frontier (range (d t)))) ?_
      (fun _ _ _ _ _ _ h g => h.trans g) (fun _ _ _ _ h => h.symm) (mem_univ x) (mem_univ y)
    intro z _
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds (m z))] with t h
    exact compact_isotopic_of_overlap (hd z) (hd t) h (m t)
  let o : UnitDisk := ⟨0,by simp⟩
  have mem (u : C(UnitDisk,S)) (iu : Injective u) : u o ∈ interior (range u) :=
    ((DiskRegion.of_homeomorph (u.continuous.isClosedEmbedding iu).isEmbedding.toHomeomorph
      ).interior_eq o).mpr (by simp [o])
  exact (compact_isotopic_of_overlap ik (hd _) (mem k ik) (m _)).trans
    ((all (k o) (l o)).trans (compact_isotopic_of_overlap (hd _) il (m _) (mem l il)))

theorem BoundsDisk.isotopic (a : BoundsDisk A) (b : BoundsDisk B) :
    CurveIsotopic ∅ A B :=
  (a.compact_isotopic b).isotopic

end Surface.Epstein
end
#print axioms Surface.Epstein.BoundsDisk.compact_isotopic
#print axioms Surface.Epstein.BoundsDisk.isotopic

