/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinFront
public import Foundations.SurfaceTopology.Epstein.EpsteinFinite
public import Foundations.SurfaceTopology.Epstein.EpsteinDescent

/-! # Exterior domains of compact parts of a surface -/
@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {A B C D U V W K : Set S}

theorem Region.exterior (r : Region U) : Region (closure U)ᶜ :=
  r.split.symm.region r.extc r.con r.rim

theorem Region.swap (r : Region U) : (closure (closure U)ᶜ)ᶜ = U := by
  rw [r.split.symm.cls,compl_compl]

theorem Region.only_sides (r : Region U) (s : Region V)
    (e : frontier U = frontier V) : U = V ∨ U = (closure V)ᶜ := by
  have sub : U ⊆ V ∪ (closure V)ᶜ := by
    rw [s.split.cover,← e]
    exact r.split.off
  have eq {W : Set S} (t : Region W) (f : frontier W = frontier U)
      (l : U ⊆ W) : U = W := by
    have inc : W ⊆ U ∪ (closure U)ᶜ := by
      rw [r.split.cover,← f]
      exact t.split.off
    obtain ⟨x,hx⟩ := r.con.nonempty
    exact Subset.antisymm l (t.con.isPreconnected.subset_left_of_subset_union r.op r.split.ob
      r.split.dis inc ⟨x,l hx,hx⟩)
  exact (choose_side r.con.isPreconnected s.op s.split.ob s.split.dis sub).imp
    (eq s e.symm) (eq s.exterior (s.split.fb.trans e.symm))

variable [T2Space S] [ChartedSpace Plane S]

theorem Region.chart_of_disk (r : Region U) (k : IsDiskRegion U) :
    ∃ f : ℂ → S, IsOpenEmbedding f ∧ range f = U := by
  let e := (DiskRegion.of_homeomorph k.some).planeInterior
  refine ⟨_,isOpen_interior.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding,?_⟩
  rw [range_comp,e.surjective.range_eq,image_univ,Subtype.range_val,r.reg]

variable [ConnectedSpace S]

theorem unbounded_outside [NoncompactSpace S] (k : IsCompact K) (h : K.Nonempty) :
    ∃ Y : Set S, IsConnected Y ∧ Y ⊆ Kᶜ ∧ ¬ IsCompact (closure Y) := by
  let := ChartedSpace.locallyConnectedSpace Plane S
  let := ChartedSpace.locallyCompactSpace Plane S
  obtain ⟨L,kl,inL,_⟩ := exists_compact_between k isOpen_univ (subset_univ _)
  have cl := kl.isClosed
  have op := k.isClosed.isOpen_compl
  let F := connectedComponentIn Kᶜ
  have fr : frontier L ⊆ ⋃ x, F x := by
    intro x hx
    exact mem_iUnion.mpr ⟨x,mem_connectedComponentIn (fun m => hx.2 (inL m))⟩
  have lf := kl.of_isClosed_subset isClosed_frontier (show frontier L ⊆ L by
    rw [frontier,cl.closure_eq]; exact sdiff_subset)
  obtain ⟨s,cov⟩ := lf.elim_finite_subcover F (fun _ => op.connectedComponentIn) fr
  by_contra! bad
  have comp (x) : IsCompact (closure (F x)) := by
    by_cases t : x ∈ Kᶜ
    · exact bad (F x) (isConnected_connectedComponentIn_iff.mpr t) (connectedComponentIn_subset _ _)
    simp [F,connectedComponentIn_eq_empty t]
  have all : (univ : Set S) ⊆ L ∪ ⋃ x ∈ s, closure (F x) := by
    intro x _
    by_cases l : x ∈ L
    · exact Or.inl l
    have m : x ∈ F x := mem_connectedComponentIn (fun i => l (interior_subset (inL i)))
    have hit : (F x ∩ frontier L).Nonempty := by
      by_contra n
      have u : F x ⊆ Lᶜ ∪ interior L := by
        intro y hy
        by_cases z : y ∈ L
        · exact Or.inr (Classical.byContradiction (fun o => n ⟨y,hy,subset_closure z,o⟩))
        exact Or.inl z
      have e := (show IsPreconnected (F x) from isPreconnected_connectedComponentIn)
      have d : F x ⊆ Lᶜ := e.subset_left_of_subset_union cl.isOpen_compl isOpen_interior
        (disjoint_compl_left.mono_right interior_subset) u ⟨x,m,l⟩
      have z : closure (F x) ⊆ Kᶜ := by
        apply (closure_mono d).trans
        rw [closure_compl]
        exact compl_subset_compl.mpr inL
      have q : IsClosed (F x) := isClosed_of_closure_subset
        (e.closure.subset_connectedComponentIn (subset_closure m) z)
      have a : F x = univ := IsClopen.eq_univ ⟨q,op.connectedComponentIn⟩ ⟨x,m⟩
      obtain ⟨y,i⟩ := h
      exact d (a.symm.subset (mem_univ y)) (interior_subset (inL i))
    obtain ⟨y,j,f⟩ := hit
    obtain ⟨z,sz,zy⟩ := mem_iUnion₂.mp (cov f)
    have eq : F x = F z := (connectedComponentIn_eq j).trans (connectedComponentIn_eq zy).symm
    exact Or.inr (mem_iUnion₂.mpr ⟨z,sz,subset_closure (eq.subset m)⟩)
  have tot := (kl.union (s.isCompact_biUnion (fun x _ => comp x))).of_isClosed_subset
    isClosed_univ all
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace S)
    (isCompact_univ_iff.mp tot)

theorem Round.region (d : Round D) : Region D := by
  obtain ⟨x,hx⟩ := Jordan.con d.rim |>.nonempty
  have f := d.split
  have a : D.Nonempty :=
    (touches (frontier_subset_closure hx) isOpen_univ (mem_univ _)).mono inter_subset_right
  have b : (closure D)ᶜ.Nonempty :=
    (touches (frontier_subset_closure (f.fb.symm.subset hx)) isOpen_univ
      (mem_univ _)).mono inter_subset_right
  exact f.region (part_connected (Jordan.sides d.rim) d.rim f a)
    (part_connected (Jordan.sides d.rim) d.rim f.symm b) d.rim

end Surface.Epstein
end

