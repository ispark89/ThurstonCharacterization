/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPositionGrid
public import Foundations.SurfaceTopology.Bigon.SurfaceBigonLift
public import Foundations.SurfaceTopology.Disk.DiskCrosscut
public import Foundations.SurfaceTopology.Disk.SurfaceInvariance

/-! # A transverse proper crosscut -/
@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Surface.Disk
open Set Function Surface Thurston Topology Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.Position
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {D U A B : Set S} {x y z : S}


variable [T2Space S] [ChartedSpace Plane S]

theorem transverse_crosscut (j : Nonempty (D ≃ₜ Circle)) (hx : x ∉ D) (hz : z ∉ D)
    (o : IsOpen U) (out : x ∉ U) (c : IsPreconnected U)
    (a : Path x z) (ia : Injective a) (ins : ∀ t ∈ Ioo (0:I) 1, a t ∈ U) :
    ∃ b : Path x z, Injective b ∧ CrossesLocally (range b) D ∧
      ∀ t ∈ Ioo (0:I) 1, b t ∈ U := by
  have cl := (isCompact_iff_compactSpace.mpr j.some.symm.compactSpace).isClosed
  have op := cl.isOpen_compl.preimage a.continuous
  have h : (0:I) < 1 := zero_lt_one
  obtain ⟨l,hl,s⟩ := exists_Ico_subset_of_mem_nhds
    (op.mem_nhds (show (0:I) ∈ a ⁻¹' Dᶜ by change a 0 ∉ D; rwa [a.source])) ⟨1,h⟩
  obtain ⟨r,hr,t⟩ := exists_Ioc_subset_of_mem_nhds
    (op.mem_nhds (show (1:I) ∈ a ⁻¹' Dᶜ by change a 1 ∉ D; rwa [a.target])) ⟨0,h⟩
  obtain ⟨p,hp,pl⟩ := exists_between hl
  obtain ⟨q,rq,hq⟩ := exists_between hr
  let L : Path x (a p) := (a.subpath 0 p).cast a.source.symm rfl
  let R : Path (a q) z := (a.subpath q 1).cast rfl a.target.symm
  have li : Injective L := inj_subpath ia hp.ne
  have ri : Injective R := inj_subpath ia hq.ne
  have lv : range L = a '' Icc 0 p := a.range_subpath_of_le 0 p bot_le
  have rv : range R = a '' Icc q 1 := a.range_subpath_of_le q 1 le_top
  have noL : ∀ w ∈ range L, w ∉ D := by
    rw [lv]
    rintro _ ⟨u,b,rfl⟩
    exact s ⟨b.1,b.2.trans_lt pl⟩
  have noR : ∀ w ∈ range R, w ∉ D := by
    rw [rv]
    rintro _ ⟨u,b,rfl⟩
    exact t ⟨rq.trans_le b.1,b.2⟩
  have off : x ∉ range R := by
    rw [rv]
    rintro ⟨u,b,eq⟩
    exact (lt_of_le_of_lt bot_le rq).not_ge (b.1.trans (ia (eq.trans a.source.symm)).le)
  let K := insert x (insert z U)
  have sub : range a ⊆ K := by
    rintro _ ⟨u,rfl⟩
    rcases eq_or_lt_of_le (show (0:I) ≤ u from bot_le) with e|e
    · rw [← e,a.source]; exact mem_insert _ _
    rcases eq_or_lt_of_le (show u ≤ (1:I) from le_top) with f|f
    · rw [f,a.target]; exact .inr (.inl rfl)
    exact .inr (.inr (ins u ⟨e,f⟩))
  have sy : Reach D K x (a p) :=
    ⟨L,li,lv.subset.trans ((image_subset_range _ _).trans sub),miss noL⟩
  obtain ⟨m,im,sm,cm⟩ := global_reach j hx o
    (show U ⊆ K from fun _ h => .inr (.inr h)) out c
    (ins p ⟨hp,pl.trans_le le_top⟩) (noL _ ⟨1,L.target⟩) sy
    (ins q ⟨lt_of_le_of_lt bot_le rq,hq⟩) (noR _ ⟨0,R.source⟩)
  obtain ⟨b,ib,sb,cb⟩ := chase im ri cm (miss noR) (fun v _ => noR v) hx hz off
  have small := sb.trans (union_subset sm (rv.subset.trans ((image_subset_range _ _).trans sub)))
  refine ⟨b,ib,cb,?_⟩
  intro u hu
  rcases small (mem_range_self u) with n|n|n
  · exact (hu.1.ne (ib (b.source.trans n.symm))).elim
  · exact (hu.2.ne (ib (n.trans b.target.symm))).elim
  exact n

open Metric

/-- If the part of the first curve in a disk is a proper arc containing
all intersections in its relative interior, put it in transverse position. -/
theorem replace_in_disk_rel {C P : Set S} (j : Nonempty (D ≃ₜ Circle))
    {F : UnitDisk → S} (cf : Continuous F) (fi : Injective F)
    {p q : UnitDisk} (a : Path p q) (ia : Injective a)
    (hp : ‖p.val‖ = 1) (hq : ‖q.val‖ = 1)
    (oi : ∀ t ∈ Ioo (0:I) 1, ‖(a t).val‖ < 1)
    (m : C ∩ range F = range (F ∘ a))
    (inside : C ∩ D ⊆ interior (range F)) (avoid : Disjoint (range F) P) :
    ∃ A : Set S, CurveIsotopic P C A ∧ CrossesLocally A D := by
  let e := (cf.isClosedEmbedding fi).isEmbedding.toHomeomorph
  let R := DiskRegion.of_homeomorph e
  have mem (z : UnitDisk) : F z ∈ interior (range F) ↔ ‖z.val‖ < 1 := R.interior_eq _
  have out {z : UnitDisk} (h : ‖z.val‖ = 1) : F z ∉ interior (range F) :=
    fun nz => (mem z).mp nz |>.ne <| h
  have onC : range (F ∘ a) ⊆ C := m.symm.subset.trans inter_subset_left
  have hp' : F p ∉ D :=
    fun d => out hp (inside ⟨onC ⟨0,congrArg F a.source⟩,d⟩)
  have hq' : F q ∉ D :=
    fun d => out hq (inside ⟨onC ⟨1,congrArg F a.target⟩,d⟩)
  let v := a.map cf
  obtain ⟨w,iw,cw,sw⟩ := transverse_crosscut j hp' hq' isOpen_interior (out hp)
    R.interior_connected.isPreconnected v (fi.comp ia) (fun t ht => (mem _).mpr (oi _ ht))
  have rs (t : I) : w t ∈ range F := by
    rcases (show (0:I) ≤ t from bot_le).eq_or_lt with i|i
    · rw [← i,w.source]; exact mem_range_self _
    rcases (show t ≤ (1:I) from le_top).eq_or_lt with g|g
    · rw [g,w.target]; exact mem_range_self _
    exact interior_subset (sw _ ⟨i,g⟩)
  let h : I → UnitDisk := fun t => e.symm ⟨w t,rs t⟩
  have ch : Continuous h := e.symm.continuous.comp (w.continuous.subtype_mk _)
  have eq (t) : F (h t) = w t := congrArg Subtype.val (e.apply_symm_apply ⟨w t,rs t⟩)
  let b : Path p q := ⟨⟨h,ch⟩,fi ((eq 0).trans w.source),fi ((eq 1).trans w.target)⟩
  have fb : ∀ t, F (b t) = w t := eq
  have ib : Injective b := fun l r g => iw ((fb l).symm.trans ((congrArg F g).trans (fb r)))
  have ob (t : I) (l : 0 < t.val) (r : t.val < 1) : ‖(b t).val‖ < 1 :=
    (mem _).mp ((fb t).symm ▸ sw t ⟨l,r⟩)
  have fr (z : UnitDisk) (f : (e z).val ∈ frontier (range F)) : ‖z.val‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.mp z.property) (not_lt.mp (mt (mem z).mpr f.2))
  obtain ⟨u,iso,move,off,_⟩ := Surface.Bigon.surface_disk_arc_exchange e avoid fr a b ia ib
    hp hq (fun t l r => oi t ⟨l,r⟩) ob
  have exact' (t) : u (F (a t)) = w t := (move t).trans (fb t)
  have nw : range w ⊆ u '' C := by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,onC (mem_range_self t),exact' t⟩
  have either {v} (hv : v ∈ u '' C) : v ∈ range w ∨ (v ∈ C ∧ v ∉ range F) := by
    obtain ⟨d,hd,rfl⟩ := hv
    by_cases k : d ∈ range F
    · obtain ⟨t,rfl⟩ := m.subset ⟨hd,k⟩
      exact Or.inl ⟨t,(exact' t).symm⟩
    rw [off _ k]
    exact Or.inr ⟨hd,k⟩
  refine ⟨_,⟨u,iso,rfl⟩,?_⟩
  rintro v' ⟨iv,dv⟩
  have qv := (either iv).resolve_right (fun k => k.2 (interior_subset (inside ⟨k.1,dv⟩)))
  obtain ⟨s,f,g,l,r⟩ := cw _ ⟨qv,dv⟩
  have ni : v' ∈ interior (range F) := by
    obtain ⟨t,rfl⟩ := qv
    rcases (show (0:I) ≤ t from bot_le).eq_or_lt with i|i
    · exact (hp' (by rwa [← i,w.source] at dv)).elim
    rcases (show t ≤ (1:I) from le_top).eq_or_lt with g|g
    · exact (hq' (by rwa [g,w.target] at dv)).elim
    exact sw t ⟨i,g⟩
  refine ⟨s,f,g,?_,r⟩
  filter_upwards [isOpen_interior.mem_nhds ni,l] with t ht j'
  exact Iff.trans ⟨fun i => (either i).resolve_right (fun k => k.2 (interior_subset ht)),fun i => nw i⟩ j'

theorem replace_in_disk {C : Set S} (j : Nonempty (D ≃ₜ Circle))
    {F : UnitDisk → S} (cf : Continuous F) (fi : Injective F)
    {p q : UnitDisk} (a : Path p q) (ia : Injective a)
    (hp : ‖p.val‖ = 1) (hq : ‖q.val‖ = 1)
    (oi : ∀ t ∈ Ioo (0:I) 1, ‖(a t).val‖ < 1)
    (m : C ∩ range F = range (F ∘ a))
    (inside : C ∩ D ⊆ interior (range F)) :
    ∃ A : Set S, CurveIsotopic ∅ C A ∧ CrossesLocally A D :=
  replace_in_disk_rel j cf fi a ia hp hq oi m inside (disjoint_empty _)

end Surface.Epstein.Position
end

