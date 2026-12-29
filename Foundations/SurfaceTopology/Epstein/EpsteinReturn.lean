/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinReduction
@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]
open Metric
namespace Cut
variable (D : Cut S)
omit [T2Space S] in
theorem connected_fiber (t : D.caps.Space) : IsConnected (D.caps.q ⁻¹' {t}) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep t
  let A := D.caps
  change IsConnected (A.q ⁻¹' {A.q x})
  by_cases l : x ∈ A.L
  · have e : A.q ⁻¹' {A.q x} = A.L := by
      ext y
      rw [mem_preimage,mem_singleton_iff,A.eq]
      exact ⟨by rintro (rfl|h|h); exact l; exact h.1; exact (disjoint_left.mp A.dis l h.2).elim,
        fun h => Or.inr (Or.inl ⟨h,l⟩)⟩
    rw [e]; exact isConnected_range (D.edge_cont false)
  by_cases r : x ∈ A.R
  · have e : A.q ⁻¹' {A.q x} = A.R := by
      ext y; simp only [mem_preimage,mem_singleton_iff,A.eq,l,r]
      aesop
    rw [e]; exact isConnected_range (D.edge_cont true)
  have e : A.q ⁻¹' {A.q x} = {x} := by
    ext y; simp only [mem_preimage,mem_singleton_iff,A.eq,l,r]; simp
  rw [e]; exact isConnected_singleton

/-- A compact connected set joining the two edges outside both curves. -/
theorem DoubleCap.bridge {g : ℝ → S} {out : Disjoint (range D.b) (range g)}
    (h : D.DoubleCap out) :
    ∃ K : Set S, IsCompact K ∧ IsConnected K ∧
      (∀ i z, (D.edge i z).val ∈ K) ∧ Disjoint K (D.level mid ∪ range g) := by
  let := D.caps.hausdorff
  obtain ⟨_,k,inj,bd,inside⟩ := h
  choose p hp sm using inside
  let r := max ‖(p false).val‖ ‖(p true).val‖
  have lt : r < 1 := max_lt (sm _) (sm _)
  have le (i) : ‖(p i).val‖ ≤ r := by cases i; exact le_max_left _ _; exact le_max_right _ _
  let u : ↥(closedBall (0:ℂ) r) → UnitDisk :=
    fun z => ⟨z.val,closedBall_subset_closedBall lt.le z.property⟩
  have cu : Continuous u := continuous_subtypeVal.subtype_mk _
  let B := range (k ∘ u)
  have cb := k.continuous.comp cu
  have kc : IsCompact B := isCompact_range cb
  have bc : IsConnected B := by
    have cc : IsConnected (closedBall (0:ℂ) r) :=
      ⟨nonempty_closedBall.mpr ((norm_nonneg _).trans (le false)),(convex_closedBall (0:ℂ) r).isPreconnected⟩
    let := isConnected_iff_connectedSpace.mp cc
    exact isConnected_range cb
  have con := Topology.IsCoinducing.isConnected_preimage_of_isClosed D.connected_fiber
    (isQuotientMap_quotient_mk' (s:=D.caps.rel)).isCoinducing kc.isClosed bc
  have compact : IsCompact (D.caps.q ⁻¹' B) := by
    have prop := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      (show Continuous D.caps.q ∧ IsClosedMap D.caps.q ∧ ∀ y, IsCompact (D.caps.q ⁻¹' {y}) from
        ⟨continuous_quotient_mk',D.caps.closed,fun y => by
          obtain ⟨x,rfl⟩ := Quotient.exists_rep y; exact D.caps.fiber x⟩)
    exact prop.isCompact_preimage kc
  refine ⟨_,compact.image continuous_subtypeVal,con.image _ continuous_subtypeVal.continuousOn,?_,?_⟩
  · intro i z
    refine ⟨D.edge i z,?_,rfl⟩
    change D.caps.q (D.edge i z) ∈ B
    rw [D.cap_eq]
    exact ⟨⟨(p i).val,by simpa only [mem_closedBall,dist_zero_right] using le i⟩,hp i⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x,⟨z,hz⟩,rfl⟩ (m|⟨t,e⟩)
    · exact (D.incl x).property m
    · have a : D.liftOff out t = x := Subtype.ext e
      have b : k (u z) ∈ range (D.beta out) := ⟨t,(congrArg D.caps.q a).trans hz.symm⟩
      rw [← bd] at b
      obtain ⟨w,n,eq⟩ := b
      have small : ‖(u z).val‖ ≤ r := by simpa only [u,mem_closedBall,dist_zero_right] using z.property
      rw [← inj eq,n] at small
      exact lt.not_ge small

theorem DoubleCap.return_path [ChartedSpace Plane S] {g : ℝ → S}
    {out : Disjoint (range D.b) (range g)} (h : D.DoubleCap out) (hg : Simple g) :
    JoinedIn (D.level mid ∪ range g)ᶜ (D.edge false 1).val (D.edge true 1).val := by
  obtain ⟨K,_,con,edge,off⟩ := h.bridge D
  let U := (D.level mid ∪ range g)ᶜ
  have op : IsOpen U := ((D.closed_level mid).union
    (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace).isClosed).isOpen_compl
  let : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace Plane S
  let : LocallyPathConnectedSpace U := op.locallyPathConnectedSpace
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp con
  let j : K → U := fun x => ⟨x.val,disjoint_left.mp off x.property⟩
  have cj : Continuous j := continuous_subtypeVal.subtype_mk _
  let a (i : Bool) : K := ⟨_,edge i 1⟩
  have p : j (a true) ∈ pathComponent (j (a false)) := by
    rw [pathComponent_eq_connectedComponent]
    exact (isPreconnected_range cj).subset_connectedComponent (mem_range_self (a false))
      (mem_range_self (a true))
  have q : Joined (j (a false)) (j (a true)) := p
  exact ⟨q.somePath.map continuous_subtypeVal,fun t => (q.somePath t).property⟩
end Cut
end Surface.Epstein
end
#print axioms Surface.Epstein.Cut.DoubleCap.return_path
