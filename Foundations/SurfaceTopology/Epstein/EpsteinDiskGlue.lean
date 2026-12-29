/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.SurfaceInvariance
public import Foundations.SurfaceTopology.Bigon.PlanarReturnDisk

/-! # Gluing closed disks along a single boundary arc -/
@[expose] public section
open Surface.Annulus Surface.Bigon Surface.Disk Surface.Separation
open Set Function Surface Thurston Thurston.Sphere Topology Metric
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- An arc covers every subarc that shares its endpoints. -/
theorem eq_of_subarc {x y : X} {a b : Path x y} (ia : Injective a)
    (s : range b ⊆ range a) : range b = range a := by
  let e := (a.continuous.isClosedEmbedding ia).isEmbedding.toHomeomorph
  let r : I → range a := fun t => ⟨b t,s (mem_range_self t)⟩
  have c : Continuous (e.symm ∘ r) := e.symm.continuous.comp (b.continuous.subtype_mk _)
  have l : e.symm (r 0) = 0 := e.symm_apply_eq.mpr (Subtype.ext (b.source.trans a.source.symm))
  have h : e.symm (r 1) = 1 := e.symm_apply_eq.mpr (Subtype.ext (b.target.trans a.target.symm))
  refine Subset.antisymm s ?_
  rintro _ ⟨t,rfl⟩
  obtain ⟨z,_,hz⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (0:I)) (mem_univ (1:I)) c.continuousOn
    (show t ∈ Icc (e.symm (r 0)) (e.symm (r 1)) by rw [l,h]; exact ⟨bot_le,le_top⟩)
  exact ⟨z,congrArg Subtype.val (e.symm_apply_eq.mp hz)⟩

/-- The complementary closed arc with the same ordered endpoints. -/
theorem other_arc {D : Set Y} (hd : Nonempty (D ≃ₜ Circle))
    {a : I → Y} (ca : Continuous a) (ia : Injective a) (sub : range a ⊆ D) :
    ∃ b : Path (a 0) (a 1), Injective b ∧ range a ∪ range b = D ∧
      range a ∩ range b = {a 0,a 1} := by
  obtain ⟨u,v,iu,iv,j,k⟩ := jordan_paths hd (sub (mem_range_self 0)) (sub (mem_range_self 1))
    (ia.ne zero_ne_one)
  let A := a '' Ioo 0 1
  have small : A ⊆ range u ∪ range v := by rw [j]; exact (image_subset_range _ _).trans sub
  have choice : A ⊆ range u ∨ A ⊆ range v := by
    by_contra! h
    obtain ⟨z,hz,nz⟩ := not_subset.mp h.1
    obtain ⟨w,hw,nw⟩ := not_subset.mp h.2
    have ac : IsPreconnected A := isPreconnected_Ioo.image a ca.continuousOn
    obtain ⟨_,⟨t,ht,rfl⟩,p,q⟩ := isPreconnected_closed_iff.mp ac _ _
      (isCompact_range u.continuous).isClosed (isCompact_range v.continuous).isClosed small
      ⟨w,hw,(small hw).resolve_right nw⟩ ⟨z,hz,(small hz).resolve_left nz⟩
    rcases k.subset ⟨p,q⟩ with l|r
    · exact ht.1.ne' (ia l)
    · exact ht.2.ne (ia r)
  have same {p : Path (a 0) (a 1)} (ip : Injective p) (s : A ⊆ range p) :
      range a = range p := by
    let l : Path (a 0) (a 1) := ⟨⟨a,ca⟩,rfl,rfl⟩
    apply eq_of_subarc (b:=l) ip
    rintro _ ⟨t,rfl⟩
    rcases (show (0:I) ≤ t from bot_le).eq_or_lt with e|e
    · rw [← e]; exact ⟨0,p.source⟩
    rcases (show t ≤ (1:I) from le_top).eq_or_lt with f|f
    · rw [f]; exact ⟨1,p.target⟩
    exact s ⟨t,⟨e,f⟩,rfl⟩
  rcases choice with l|r
  · exact ⟨v,iv,by rw [same iu l,j],by rw [same iu l,k]⟩
  · exact ⟨u,iu,by rw [same iv r,union_comm,j],by rw [same iv r,inter_comm,k]⟩

omit [T2Space X] in
private theorem arc_agreement {a : I → X} (ia : Injective a)
    {b : Path (a 0) (a 1)} (ib : Injective b)
    (meet : range a ∩ range b = {a 0,a 1}) (s t : I) :
    a s = b t ↔ s = t ∧ (s = 0 ∨ s = 1) := by
  constructor
  · intro e
    rcases meet.subset ⟨mem_range_self s,⟨t,e.symm⟩⟩ with l|r
    · have h := ia l
      exact ⟨h.trans (ib (e.symm.trans (l.trans b.source.symm))).symm,Or.inl h⟩
    · have h := ia r
      exact ⟨h.trans (ib (e.symm.trans (r.trans b.target.symm))).symm,Or.inr h⟩
  · rintro ⟨rfl,rfl|rfl⟩
    · exact b.source.symm
    · exact b.target.symm

private theorem map_arc {D : Set Y} (hd : Nonempty (D ≃ₜ Circle))
    {a b : I → Y} (ca : Continuous a) (ia : Injective a) (sa : range a ⊆ D)
    (cb : Continuous b) (ib : Injective b) (sb : range b ⊆ D) :
    ∃ E : D ≃ₜ D, ∀ t, (E ⟨a t,sa (mem_range_self t)⟩).val = b t := by
  obtain ⟨u,iu,au,mu⟩ := other_arc hd ca ia sa
  obtain ⟨v,iv,bv,mv⟩ := other_arc hd cb ib sb
  let A := (ca.isClosedEmbedding ia).isEmbedding.toHomeomorph
  let B := (cb.isClosedEmbedding ib).isEmbedding.toHomeomorph
  let U := (u.continuous.isClosedEmbedding iu).isEmbedding.toHomeomorph
  let V := (v.continuous.isClosedEmbedding iv).isEmbedding.toHomeomorph
  let L := A.symm.trans B
  let R := U.symm.trans V
  have lm (s : I) : L (A s) = B s := by rw [Homeomorph.trans_apply,A.symm_apply_apply]
  have rm (s : I) : R (U s) = V s := by rw [Homeomorph.trans_apply,U.symm_apply_apply]
  have agree (x : range a) (y : range u) : (L x).val = (R y).val ↔ x.val = y.val := by
    obtain ⟨s,rfl⟩ := A.surjective x
    obtain ⟨t,rfl⟩ := U.surjective y
    rw [lm,rm]
    exact (arc_agreement ib iv mv s t).trans (arc_agreement ia iu mu s t).symm
  obtain ⟨G,gl,_⟩ := glue_compact_homeos (isCompact_range ca) (isCompact_range u.continuous)
    L R agree
  refine ⟨(Homeomorph.setCongr au.symm).trans (G.trans (Homeomorph.setCongr bv)),fun t => ?_⟩
  exact (gl (A t)).trans (congrArg Subtype.val (lm t))

private def roundRim : Set Y := OnePoint.some '' sphere (0:ℂ) 1

private def roundMap : Circle ≃ₜ roundRim :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _

/-- An arbitrary parametrized boundary arc may be sent to any other
parametrized boundary arc. Only the boundary map is extended radially. -/
theorem match_circle_arcs {a b : I → Circle}
    (ca : Continuous a) (ia : Injective a) (cb : Continuous b) (ib : Injective b) :
    ∃ H : Circle ≃ₜ Circle, ∀ t, H (a t) = b t := by
  let j : Circle → Y := Subtype.val ∘ roundMap
  have cj : Continuous j := continuous_subtypeVal.comp roundMap.continuous
  have ij : Injective j := Subtype.val_injective.comp roundMap.injective
  obtain ⟨g,h⟩ := map_arc ⟨roundMap.symm⟩ (cj.comp ca) (ij.comp ia)
    (by rintro _ ⟨t,rfl⟩; exact (roundMap _).property) (cj.comp cb) (ij.comp ib)
    (by rintro _ ⟨t,rfl⟩; exact (roundMap _).property)
  exact ⟨(roundMap.trans g).trans roundMap.symm,fun t =>
    roundMap.symm_apply_eq.mpr (Subtype.ext (h t))⟩

private theorem pull_boundary [ChartedSpace Plane X] {A : Set X}
    (e : UnitDisk ≃ₜ A) {a : I → X} (ca : Continuous a) (ia : Injective a)
    (sa : range a ⊆ frontier A) :
    ∃ u : I → Circle, Continuous u ∧ Injective u ∧
      ∀ t, (e ⟨(u t).val,sphere_subset_closedBall (u t).property⟩).val = a t := by
  have closed := (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed
  have m (t) : a t ∈ A := closed.closure_eq.subset (sa (mem_range_self t)).1
  let g (t) := e.symm ⟨a t,m t⟩
  have cg : Continuous g := e.symm.continuous.comp (ca.subtype_mk _)
  have ge (t) : (e (g t)).val = a t := congrArg Subtype.val (e.apply_symm_apply _)
  have p (t) : (g t).val ∈ sphere (0:ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hi : ‖(g t).val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using (g t).property
    refine le_antisymm hi (not_lt.mp (fun h => (sa (mem_range_self t)).2 ?_))
    have mem : (e (g t)).val ∈ interior A := ((DiskRegion.of_homeomorph e).interior_eq _).mpr h
    rwa [ge] at mem
  let u (t) : Circle := ⟨(g t).val,p t⟩
  refine ⟨u,(continuous_subtypeVal.comp cg).subtype_mk _,?_,ge⟩
  intro s t h
  exact ia ((ge s).symm.trans ((congrArg (fun z => (e z).val)
    (show g s = g t from Subtype.ext (congrArg (fun z : Circle => z.val) h))).trans (ge t)))

variable [ChartedSpace Plane X] {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace Plane Z]

theorem match_disk_arcs {A : Set X} {B : Set Z}
    (e : UnitDisk ≃ₜ A) (f : UnitDisk ≃ₜ B)
    {a : I → X} {b : I → Z}
    (ca : Continuous a) (ia : Injective a) (sa : range a ⊆ frontier A)
    (cb : Continuous b) (ib : Injective b) (sb : range b ⊆ frontier B) :
    ∃ H : A ≃ₜ B, ∀ t (ht : a t ∈ A), (H ⟨a t,ht⟩).val = b t := by
  obtain ⟨u,cu,iu,eu⟩ := pull_boundary e ca ia sa
  obtain ⟨v,cv,iv,fv⟩ := pull_boundary f cb ib sb
  obtain ⟨h,p⟩ := match_circle_arcs cu iu cv iv
  obtain ⟨d,q⟩ := radial_disk_extension h
  refine ⟨e.symm.trans (d.trans f),fun t ht => ?_⟩
  have l := e.symm_apply_eq.mpr (Subtype.ext (eu t).symm :
    (⟨a t,ht⟩ : A) = e ⟨(u t).val,sphere_subset_closedBall (u t).property⟩)
  have r : d ⟨(u t).val,sphere_subset_closedBall (u t).property⟩ =
      ⟨(v t).val,sphere_subset_closedBall (v t).property⟩ :=
    Subtype.ext ((q _).trans (congrArg Subtype.val (p t)))
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,l,r]
  exact fv t

open Pants

/-- A model of the two pieces is obtained by cutting a round disk
along a diameter. -/
private theorem split_model :
    ∃ (U V : Set Y) (a : I → Y), Continuous a ∧ Injective a ∧
      Nonempty (UnitDisk ≃ₜ U) ∧ Nonempty (UnitDisk ≃ₜ V) ∧ U ∩ V = range a ∧
      U ∩ V ⊆ frontier U ∩ frontier V ∧ Nonempty (UnitDisk ≃ₜ ↥(U ∪ V)) := by
  have hd : Nonempty (roundRim ≃ₜ Circle) := ⟨roundMap.symm⟩
  let p : Y := (0:ℂ)
  have hp : p ∉ roundRim := by
    rintro ⟨w,hw,eq⟩
    have wz : w = 0 := OnePoint.coe_injective eq
    subst w
    simp at hw
  obtain ⟨e,he⟩ := closed_jordan_disk hd hp
  let d (t : I) : UnitDisk := ⟨((2*t.val-1:ℝ):ℂ),by
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [t.property.1,t.property.2]⟩
  let a (t : I) := (e (d t)).val
  have cd : Continuous d := by unfold d; fun_prop
  have ca : Continuous a := continuous_subtypeVal.comp (e.continuous.comp cd)
  have ia : Injective a := by
    intro s t h
    have st := congrArg (fun z : UnitDisk => z.val.re) (e.injective (Subtype.ext h))
    simp only [d,Complex.ofReal_re] at st
    exact Subtype.ext (by linarith)
  have inside (t : I) (l : 0 < t.val) (r : t.val < 1) : a t ∈ side roundRim p := by
    have m : a t ∈ closure (side roundRim p) := (e (d t)).property
    rw [closure_eq_self_union_frontier (side roundRim p),frontier_jordan_side hd hp] at m
    refine m.resolve_right (fun h => ?_)
    have lt : ‖(d t).val‖ < 1 := by
      simp only [d,Complex.norm_real,Real.norm_eq_abs,abs_lt]
      constructor <;> linarith
    exact lt.ne ((he _).mp h)
  obtain ⟨U,V,k⟩ := sphere_crosscut hd hp ca ia ((he _).mpr (by norm_num [d]))
    ((he _).mpr (by norm_num [d])) inside
  obtain ⟨u,hu⟩ := sphere_domain_disk k.open_left k.connected_left k.circle_left
  obtain ⟨v,hv⟩ := sphere_domain_disk k.open_right k.connected_right k.circle_right
  have regular {W : Set Y} (w : UnitDisk ≃ₜ closure W)
      (h : ∀ z : UnitDisk, (w z).val ∈ W ↔ ‖z.val‖ < 1) : interior (closure W) = W := by
    ext z
    by_cases m : z ∈ closure W
    · obtain ⟨s,hs⟩ := w.surjective ⟨z,m⟩
      have wz : (w s).val = z := congrArg Subtype.val hs
      rw [← wz]
      exact ((DiskRegion.of_homeomorph w).interior_eq s).trans (h s).symm
    exact iff_of_false (fun n => m (interior_subset n)) (fun n => m (subset_closure n))
  have du := k.disjoint.closure_right k.open_left
  have dv := k.disjoint.closure_left k.open_right
  have bound : closure U ∩ closure V ⊆ frontier (closure U) ∩ frontier (closure V) := by
    rw [frontier,frontier,closure_closure,closure_closure,regular u hu,regular v hv]
    exact fun _ m => ⟨⟨m.1,fun n => disjoint_left.mp du n m.2⟩,
      ⟨m.2,fun n => disjoint_left.mp dv m.1 n⟩⟩
  have meet : closure U ∩ closure V = range a := by
    refine Subset.antisymm ?_ (k.seam.symm.subset.trans
      (inter_subset_inter frontier_subset_closure frontier_subset_closure))
    rintro z ⟨zu,zv⟩
    exact k.seam.subset ⟨⟨zu,fun w => disjoint_left.mp du (interior_subset w) zv⟩,
      ⟨zv,fun w => disjoint_left.mp dv zu (interior_subset w)⟩⟩
  have cover : closure U ∪ closure V = closure (side roundRim p) := by
    rw [← closure_union,k.cover]
    refine Subset.antisymm (closure_mono sdiff_subset) (closure_minimal ?_ isClosed_closure)
    intro z hz
    by_cases n : z ∈ range a
    · rw [← k.cover,closure_union]
      exact Or.inl (meet.symm.subset n).1
    exact subset_closure ⟨hz,n⟩
  exact ⟨closure U,closure V,a,ca,ia,⟨u⟩,⟨v⟩,meet,bound,
    ⟨e.trans (Homeomorph.setCongr cover.symm)⟩⟩

/-- Two closed disks glued precisely along a common boundary arc form a disk. -/
theorem glue_disks {A B : Set X} (e : UnitDisk ≃ₜ A) (f : UnitDisk ≃ₜ B)
    {a : I → X} (ca : Continuous a) (ia : Injective a) (seam : A ∩ B = range a)
    (bound : A ∩ B ⊆ frontier A ∩ frontier B) : Nonempty (UnitDisk ≃ₜ ↥(A ∪ B)) := by
  obtain ⟨U,V,b,cb,ib,⟨u⟩,⟨v⟩,meet,bd,⟨g⟩⟩ := split_model
  obtain ⟨L,l⟩ := match_disk_arcs u e cb ib (meet.symm.subset.trans
    (bd.trans inter_subset_left)) ca ia (seam.symm.subset.trans (bound.trans inter_subset_left))
  obtain ⟨R,r⟩ := match_disk_arcs v f cb ib (meet.symm.subset.trans
    (bd.trans inter_subset_right)) ca ia (seam.symm.subset.trans (bound.trans inter_subset_right))
  have m (t : I) := meet.symm.subset (mem_range_self t)
  have agree (s : U) (t : V) : (L s).val = (R t).val ↔ s.val = t.val := by
    constructor
    · intro h
      obtain ⟨i,hi⟩ := seam.subset ⟨(L s).property,h.symm ▸ (R t).property⟩
      have s' := L.injective (Subtype.ext ((l i (m i).1).trans hi))
      have t' := R.injective (Subtype.ext ((r i (m i).2).trans (hi.trans h)))
      exact (congrArg Subtype.val s').symm.trans (congrArg Subtype.val t')
    · intro h
      obtain ⟨i,hi⟩ := meet.subset ⟨s.property,h.symm ▸ t.property⟩
      have hs : (⟨b i,(m i).1⟩ : U) = s := Subtype.ext hi
      have ht : (⟨b i,(m i).2⟩ : V) = t := Subtype.ext (hi.trans h)
      rw [← hs,← ht,l,r]
  obtain ⟨G,_⟩ := glue_compact_homeos (isCompact_iff_compactSpace.mpr u.compactSpace)
    (isCompact_iff_compactSpace.mpr v.compactSpace) L R agree
  exact ⟨g.trans G⟩

end Surface.Epstein
end
