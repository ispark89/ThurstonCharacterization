/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.DiskIsotopy
public import Foundations.SurfaceTopology.Annulus.AnnulusCells

@[expose] public section
open Surface.Annulus Surface.Separation Surface.Curves
/-! # Proper embedded arcs in a disk -/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Disk
open Pants

private theorem arc_ends {D : Set Y} {p x y : Y} (a : Path x y)
    (hx : x ∈ D) (hy : y ∈ D)
    (in' : ∀ t : I, 0 < t.val → t.val < 1 → a t ∈ side D p) :
    range a ∩ D = {x,y} := by
  refine Subset.antisymm ?_ (pair_subset_iff.mpr ⟨⟨⟨0,a.source⟩,hx⟩,⟨⟨1,a.target⟩,hy⟩⟩)
  rintro z ⟨⟨t,rfl⟩,hd⟩
  rcases t.property.1.eq_or_lt with h|h
  · exact Or.inl ((congrArg a (Subtype.ext h.symm)).trans a.source)
  rcases t.property.2.eq_or_lt with j|j
  · exact Or.inr ((congrArg a (Subtype.ext j)).trans a.target)
  exact (side_sub _ _ (in' t h j) hd).elim

private theorem cut_pair {D : Set Y} {p x y : Y} (a : Path x y)
    (ia : Injective a) (L R : Path x y) (iL : Injective L) (iR : Injective R)
    (bd : range L ∪ range R = D) (hd : Nonempty (D ≃ₜ Circle))
    (hp : p ∉ D) (hx : x ∈ D) (hy : y ∈ D)
    (in' : ∀ t : I, 0 < t.val → t.val < 1 → a t ∈ side D p) :
    ∃ U V, SphereCut D p (range a) U V ∧
      frontier U = range a ∪ range L ∧ frontier V = range a ∪ range R := by
  have ends := arc_ends a hx hy in'
  obtain ⟨U,V,k⟩ := sphere_crosscut hd hp a.continuous ia (a.source.symm ▸ hx)
    (a.target.symm ▸ hy) in'
  have has {S T : Set Y} (h : SphereCut D p (range a) S T) : ¬ frontier S ⊆ range a := by
    intro m
    have cl := (jordan_arc_complement h.circle_left a.continuous ia
      (h.seam.symm.subset.trans inter_subset_left)).2
    have top : a 0 ∈ closure (frontier S \ range a) := by
      rw [cl]
      exact ⟨(h.seam.symm.subset (mem_range_self _)).1,fun n => n.2 (Or.inl rfl)⟩
    rw [sdiff_eq_empty.mpr m,closure_empty] at top
    exact top
  have both {S T : Set Y} (h : SphereCut D p (range a) S T) (ct : D ⊆ frontier T) : False := by
    apply has h
    intro z m
    exact h.seam.subset ⟨m,(h.edges.subset (Or.inl m)).elim (@ct z)
      (fun i => (h.seam.symm.subset i).2)⟩
  have eq {S T X Z : Set Y} (h : SphereCut D p (range a) S T) (un : X ∪ Z = D)
      (xs : X ⊆ frontier S) (zt : Z ⊆ frontier T) :
      frontier S = range a ∪ X := by
    refine Subset.antisymm ?_ (union_subset (h.seam.symm.subset.trans inter_subset_left) xs)
    intro z m
    rcases h.edges.subset (Or.inl m) with i|i
    · rcases un.symm.subset i with n|n
      · exact Or.inr n
      · exact Or.inl (h.seam.subset ⟨m,zt n⟩)
    exact Or.inl i
  have bd' := (union_comm _ _).trans bd
  rcases closed_arc_choice k L iL (subset_union_left.trans bd.subset) ends with i|i <;>
    rcases closed_arc_choice k R iR (subset_union_right.trans bd.subset) ends with j|j
  · exact (both k.swap (bd.symm.subset.trans (union_subset i j))).elim
  · exact ⟨U,V,k,eq k bd i j,eq k.swap bd' j i⟩
  · exact ⟨V,U,k.swap,eq k.swap bd i j,eq k bd' j i⟩
  · exact (both k (bd.symm.subset.trans (union_subset i j))).elim

private theorem path_homeo {x y : Y} (a : Path x y) (ia : Injective a) :
    ∃ e : I ≃ₜ ↥(range a), ∀ t, (e t).val = a t :=
  ⟨(a.continuous.isClosedEmbedding ia).isEmbedding.toHomeomorph,fun _ => rfl⟩

private theorem boundary_exchange {D U W : Set Y} {x y : Y} (a b L : Path x y)
    (ia : Injective a) (ib : Injective b) (ea : range a ∩ D = {x,y})
    (eb : range b ∩ D = {x,y}) (sub : range L ⊆ D)
    (u : frontier U = range a ∪ range L) (w : frontier W = range b ∪ range L) :
    ∃ h : ↥(frontier U) ≃ₜ ↥(frontier W),
      (∀ t, (h ⟨a t,u.symm.subset (Or.inl (mem_range_self t))⟩).val = b t) ∧
      ∀ z (hz : z ∈ range L), (h ⟨z,u.symm.subset (Or.inr hz)⟩).val = z := by
  obtain ⟨e,he⟩ := path_homeo a ia
  obtain ⟨f,hf⟩ := path_homeo b ib
  let g := e.symm.trans f
  have param (t : I) : (g ⟨a t,mem_range_self t⟩).val = b t := by
    have eq : e t = ⟨a t,mem_range_self t⟩ := Subtype.ext (he t)
    rw [← eq,Homeomorph.trans_apply,e.symm_apply_apply,hf]
  have agree (z : range a) (v : range L) : (g z).val = v.val ↔ z.val = v.val := by
    obtain ⟨t,rfl⟩ := e.surjective z
    have p' : (g (e t)).val = b t := by rw [Homeomorph.trans_apply,e.symm_apply_apply,hf]
    rw [p',he]
    have same (h : a t ∈ D) : a t = b t := by
      rcases ea.subset ⟨mem_range_self t,h⟩ with l|r
      · rw [ia (l.trans a.source.symm),a.source,b.source]
      · rw [ia (r.trans a.target.symm),a.target,b.target]
    have same' (h : b t ∈ D) : b t = a t := by
      rcases eb.subset ⟨mem_range_self t,h⟩ with l|r
      · rw [ib (l.trans b.source.symm),a.source,b.source]
      · rw [ib (r.trans b.target.symm),a.target,b.target]
    exact ⟨fun h => (same' (h.symm ▸ sub v.property)).symm.trans h,
      fun h => (same (h.symm ▸ sub v.property)).symm.trans h⟩
  obtain ⟨G,left,right⟩ := glue_compact_homeos (isCompact_range a.continuous)
    (isCompact_range L.continuous) g (Homeomorph.refl _) (fun z v => agree z v)
  let h := (Homeomorph.setCongr u).trans (G.trans (Homeomorph.setCongr w.symm))
  exact ⟨h,fun t => (left ⟨a t,mem_range_self t⟩).trans (param t),
    fun z hz => right ⟨z,hz⟩⟩

private theorem cut_closed {D T U V : Set Y} {p : Y} (k : SphereCut D p T U V)
    (hd : Nonempty (D ≃ₜ Circle)) (hp : p ∉ D) :
    closure U ∩ closure V = T ∧ closure U ∪ closure V = closure (side D p) := by
  have du := k.disjoint.closure_right k.open_left
  have dv := k.disjoint.closure_left k.open_right
  constructor
  · refine Subset.antisymm ?_ (k.seam.symm.subset.trans (inter_subset_inter frontier_subset_closure frontier_subset_closure))
    rintro z ⟨zu,zv⟩
    exact k.seam.subset ⟨⟨zu,fun u => disjoint_left.mp du (interior_subset u) zv⟩,
      ⟨zv,fun v => disjoint_left.mp dv zu (interior_subset v)⟩⟩
  · rw [closure_eq_self_union_frontier U,closure_eq_self_union_frontier V]
    rw [show U ∪ frontier U ∪ (V ∪ frontier V) = (U ∪ V) ∪ (frontier U ∪ frontier V) by
      ext z; simp only [mem_union]; tauto,k.cover,k.edges]
    rw [closure_eq_self_union_frontier (side D p),frontier_jordan_side hd hp]
    have sub : T ⊆ side D p ∪ D := by
      intro z hz
      have zu := (k.seam.symm.subset hz).1
      have h : z ∈ closure (side D p) := closure_mono
        (fun z hz => (k.cover.subset (Or.inl hz)).1) zu.1
      rw [closure_eq_self_union_frontier (side D p),frontier_jordan_side hd hp] at h
      exact h
    ext z
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (⟨h,_⟩|h|h)
      · exact Or.inl h
      · exact Or.inr h
      · exact sub h
    · rintro (h|h)
      · by_cases m : z ∈ T
        · exact Or.inr (Or.inr m)
        · exact Or.inl ⟨h,m⟩
      · exact Or.inr (Or.inl h)

/-- Two proper crosscuts in a closed Jordan disk with the same endpoints
are carried to each other, with their full parametrizations, by a
disk homeomorphism fixing the outer boundary pointwise. -/
theorem jordan_crosscut_homeomorph {D : Set Y} {p x y : Y} (a b : Path x y)
    (ia : Injective a) (ib : Injective b) (hd : Nonempty (D ≃ₜ Circle))
    (hp : p ∉ D) (hx : x ∈ D) (hy : y ∈ D)
    (ina : ∀ t : I, 0 < t.val → t.val < 1 → a t ∈ side D p)
    (inb : ∀ t : I, 0 < t.val → t.val < 1 → b t ∈ side D p) :
    ∃ e : ↥(closure (side D p)) ≃ₜ ↥(closure (side D p)),
      (∀ t (ha : a t ∈ closure (side D p)), (e ⟨a t,ha⟩).val = b t) ∧
      ∀ z (_ : z ∈ D) (h : z ∈ closure (side D p)), (e ⟨z,h⟩).val = z := by
  have ne : x ≠ y := fun e => zero_ne_one (ia (a.source.trans (e.trans a.target.symm)))
  obtain ⟨L,R,iL,iR,bd,_⟩ := jordan_paths hd hx hy ne
  obtain ⟨U,V,k,u,v⟩ := cut_pair a ia L R iL iR bd hd hp hx hy ina
  obtain ⟨W,Z,j,w,z⟩ := cut_pair b ib L R iL iR bd hd hp hx hy inb
  have ea := arc_ends a hx hy ina
  have eb := arc_ends b hx hy inb
  obtain ⟨hL,al,lfix⟩ := boundary_exchange a b L ia ib ea eb (subset_union_left.trans bd.subset) u w
  obtain ⟨hR,ar,rfix⟩ := boundary_exchange a b R ia ib ea eb (subset_union_right.trans bd.subset) v z
  obtain ⟨E,eE⟩ := jordan_disk_extension k.open_left k.connected_left j.open_left j.connected_left
    k.circle_left j.circle_left hL
  obtain ⟨F,eF⟩ := jordan_disk_extension k.open_right k.connected_right j.open_right j.connected_right
    k.circle_right j.circle_right hR
  have pE (t : I) : (E ⟨a t,frontier_subset_closure (u.symm.subset (Or.inl (mem_range_self t)))⟩).val = b t :=
    (eE ⟨a t,u.symm.subset (Or.inl (mem_range_self t))⟩).trans (al t)
  have pF (t : I) : (F ⟨a t,frontier_subset_closure (v.symm.subset (Or.inl (mem_range_self t)))⟩).val = b t :=
    (eF ⟨a t,v.symm.subset (Or.inl (mem_range_self t))⟩).trans (ar t)
  obtain ⟨meet,all⟩ := cut_closed k hd hp
  obtain ⟨meet',all'⟩ := cut_closed j hd hp
  have match' (s : closure U) (t : closure V) : (E s).val = (F t).val ↔ s.val = t.val := by
    constructor
    · intro h
      obtain ⟨i,hi⟩ := meet'.subset ⟨(E s).property,h.symm ▸ (F t).property⟩
      have s' := E.injective (Subtype.ext ((pE i).trans hi))
      have t' := F.injective (Subtype.ext ((pF i).trans (hi.trans h)))
      exact (congrArg Subtype.val s').symm.trans (congrArg Subtype.val t')
    · intro h
      obtain ⟨i,hi⟩ := meet.subset ⟨s.property,h.symm ▸ t.property⟩
      have hs : (⟨a i,frontier_subset_closure (u.symm.subset (Or.inl (mem_range_self i)))⟩ : closure U) = s :=
        Subtype.ext hi
      have ht : (⟨a i,frontier_subset_closure (v.symm.subset (Or.inl (mem_range_self i)))⟩ : closure V) = t :=
        Subtype.ext (hi.trans h)
      rw [← hs,← ht,pE,pF]
  obtain ⟨G,gE,gF⟩ := glue_compact_homeos isClosed_closure.isCompact isClosed_closure.isCompact E F match'
  let H := (Homeomorph.setCongr all.symm).trans (G.trans (Homeomorph.setCongr all'))
  refine ⟨H,?_,?_⟩
  · intro t ht
    exact (gE ⟨a t,frontier_subset_closure (u.symm.subset (Or.inl (mem_range_self t)))⟩).trans (pE t)
  · intro t ht _
    rcases bd.symm.subset ht with l|r
    · exact (gE ⟨t,frontier_subset_closure (u.symm.subset (Or.inr l))⟩).trans
        ((eE ⟨t,u.symm.subset (Or.inr l)⟩).trans (lfix t l))
    · exact (gF ⟨t,frontier_subset_closure (v.symm.subset (Or.inr r))⟩).trans
        ((eF ⟨t,v.symm.subset (Or.inr r)⟩).trans (rfix t r))

/-- A proper arc in the closed unit disk can be exchanged for any
other proper arc with the same endpoints, by a boundary-fixed
homeomorphism preserving its given parametrization. -/
theorem disk_crosscut_homeomorph {x y : UnitDisk} (a b : Path x y)
    (ia : Injective a) (ib : Injective b)
    (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1)
    (ina : ∀ t : I, 0 < t.val → t.val < 1 → ‖(a t).val‖ < 1)
    (inb : ∀ t : I, 0 < t.val → t.val < 1 → ‖(b t).val‖ < 1) :
    ∃ f : UnitDisk ≃ₜ UnitDisk, (∀ t, f (a t) = b t) ∧
      ∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z := by
  let D : Set Y := OnePoint.some '' Metric.sphere (0:ℂ) 1
  let p : Y := (0:ℂ)
  have hd : Nonempty (D ≃ₜ Circle) := ⟨(OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage
    (Metric.sphere (0:ℂ) 1)).symm⟩
  have hp : p ∉ D := by
    rintro ⟨w,hw,eq⟩
    have wz : w = 0 := OnePoint.coe_injective eq
    subst w
    simp at hw
  obtain ⟨e,he⟩ := closed_jordan_disk hd hp
  let k : UnitDisk → Y := fun z => (e z).val
  have ck : Continuous k := continuous_subtypeVal.comp e.continuous
  have ik : Injective k := Subtype.val_injective.comp e.injective
  have inside (z : UnitDisk) (h : ‖z.val‖ < 1) : k z ∈ side D p := by
    have m : k z ∈ closure (side D p) := (e z).property
    rw [closure_eq_self_union_frontier (side D p),frontier_jordan_side hd hp] at m
    exact m.resolve_right (fun n => h.ne ((he z).mp n))
  let A := a.map ck
  let B := b.map ck
  obtain ⟨g,ga,gfix⟩ := jordan_crosscut_homeomorph A B (ik.comp ia) (ik.comp ib) hd hp
    ((he x).mpr hx) ((he y).mpr hy) (fun t l r => inside (a t) (ina t l r))
    (fun t l r => inside (b t) (inb t l r))
  let f := (e.trans g).trans e.symm
  refine ⟨f,?_ ,?_⟩
  · intro t
    apply e.injective
    change e (e.symm (g (e (a t)))) = e (b t)
    rw [e.apply_symm_apply]
    apply Subtype.ext
    exact ga t (e (a t)).property
  · intro z hz
    apply e.injective
    change e (e.symm (g (e z))) = e z
    rw [e.apply_symm_apply]
    apply Subtype.ext
    exact gfix (k z) ((he z).mpr hz) (e z).property

/-- Local arc exchange on an arbitrary Hausdorff ambient space.
The closed disk avoids the marks and both proper arcs have the same
endpoints on its boundary. The ambient isotopy fixes the exterior
and the whole frontier of the disk, with no genus restriction. -/
theorem _root_.Surface.Bigon.surface_disk_arc_exchange {S : Type} [TopologicalSpace S] [T2Space S]
    {A P : Set S} (e : UnitDisk ≃ₜ A) (av : Disjoint A P)
    (bd : ∀ z : UnitDisk, (e z).val ∈ frontier A → ‖z.val‖ = 1)
    {x y : UnitDisk} (a b : Path x y) (ia : Injective a) (ib : Injective b)
    (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1)
    (ina : ∀ t : I, 0 < t.val → t.val < 1 → ‖(a t).val‖ < 1)
    (inb : ∀ t : I, 0 < t.val → t.val < 1 → ‖(b t).val‖ < 1) :
    ∃ u : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap u.toContinuousMap P ∧
      (∀ t, u (e (a t)).val = (e (b t)).val) ∧
      (∀ z ∉ A, u z = z) ∧ ∀ z ∈ frontier A, u z = z := by
  obtain ⟨f,hf,fix⟩ := disk_crosscut_homeomorph a b ia ib hx hy ina inb
  obtain ⟨u,iso,eq,off⟩ := disk_supported_isotopy e av bd f fix
  refine ⟨u,iso,fun t => (eq (a t)).trans (congrArg (fun z => (e z).val) (hf t)),off,?_⟩
  intro z hz
  by_cases h : z ∈ A
  · obtain ⟨x,hx'⟩ := e.surjective ⟨z,h⟩
    have hx'' : (e x).val = z := congrArg Subtype.val hx'
    have n := bd x (hx''.symm ▸ hz)
    rw [← hx'',eq,fix x n]
  · exact off z h

end Surface.Disk
end
