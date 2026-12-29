/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Curves.DisjointBaer
public import Foundations.SurfaceTopology.Separation.SideIntersection

@[expose] public section
open HyperbolicSurface.Representatives Surface.Isotopy Surface.Separation Surface.Curves
/-! # Exchanging the boundary arcs of an unmarked disk

The two circles agree away from the boundary of the exchange region.
Local connectivity on the old side prevents outside points of that side
from approaching a discarded boundary arc. Consequently the old side
with the closed region excised contains an entire new side. Applying
this to every mark on that side yields two connected regions for
the existing relative isotopy correction.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Bigon
open Pants

variable {C E U P : Set Y} {p : Y}

private theorem trimmed_side (hc : Nonempty (C ≃ₜ Circle)) (he : Nonempty (E ≃ₜ Circle))
    (op : IsOpen U) (bound : frontier U ⊆ C ∪ E) (lost : C \ E ⊆ frontier U)
    (pc : p ∈ Cᶜ) (pe : p ∈ Eᶜ) (pu : p ∉ closure U) (sub : U ⊆ side C p) :
    side E p ⊆ side C p \ closure U := by
  let V := side C p \ closure U
  have vo : IsOpen V := (open_side_of_circle hc p).sdiff isClosed_closure
  have pv : p ∈ V := ⟨mem_connectedComponentIn pc,pu⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset vo
    ⟨p,mem_connectedComponentIn pe,pv⟩ ?_
  rintro z ⟨zv,ze⟩
  have ne : z ∈ Eᶜ := side_sub _ _ ze
  have nc : z ∈ Cᶜ := by
    intro zc
    obtain ⟨W,wo,zw,we,conn⟩ := (side_local_connected hc pc
      (closed_of_circle he).isOpen_compl (x := z) ⟨zc,ne⟩).2
    obtain ⟨a,aw,au⟩ := mem_closure_iff.mp (lost ⟨zc,ne⟩).1 _ wo zw
    have inc : side C p ∩ W ⊆ U := by
      refine conn.subset_of_closure_inter_subset op ⟨a,⟨sub au,aw⟩,au⟩ ?_
      rintro x ⟨xu,xs,xw⟩
      by_contra h
      have b := bound (show x ∈ frontier U from ⟨xu,fun hx => h (interior_subset hx)⟩)
      exact b.elim (side_sub _ _ xs) (we xw)
    obtain ⟨w,hw,ws,wu⟩ := mem_closure_iff.mp zv _ wo zw
    exact wu (subset_closure (inc ⟨ws,hw⟩))
  obtain ⟨w,hw,ws,_⟩ := mem_closure_iff.mp zv _ (open_side_of_circle hc z)
    (mem_connectedComponentIn nc)
  have zs : z ∈ side C p := by rw [← same hw ws]; exact mem_connectedComponentIn nc
  refine ⟨zs,?_⟩
  intro zu
  have out : z ∉ U := by
    intro zU
    obtain ⟨w,wu,_,wh⟩ := mem_closure_iff.mp zv _ op zU
    exact wh (subset_closure wu)
  exact (bound (show z ∈ frontier U from ⟨zu,fun hx => out (interior_subset hx)⟩)).elim nc ne

/-- Exchange in a connected open region. Only the first curve is
required to be essential. The region avoids both curves, and its
boundary contains their symmetric difference and no points outside
their union. -/
theorem arc_exchange (fin : P.Finite) (ec : EssentialCurve P C) (he : Nonempty (E ≃ₜ Circle))
    (op : IsOpen U) (conn : IsConnected U) (clear : Disjoint (closure U) P)
    (offC : Disjoint U C) (_offE : Disjoint U E)
    (bound : frontier U ⊆ C ∪ E) (lost : C \ E ⊆ frontier U) (added : E \ C ⊆ frontier U) :
    CurveIsotopic P C E := by
  obtain ⟨w,wu⟩ := conn.nonempty
  have wc : w ∈ Cᶜ := disjoint_left.mp offC wu
  obtain ⟨p,pp,_,_,_,pw,_⟩ := ec.2.2 w wc
  have us : U ⊆ side C p := by
    rw [← show side C w = side C p from connectedComponentIn_eq pw]
    exact conn.isPreconnected.subset_connectedComponentIn wu (disjoint_left.mp offC)
  obtain ⟨q,⟨qp,sep⟩,_⟩ := cluster_size ec pp
  have pe' (z) (hz : z ∈ P) : z ∈ Eᶜ :=
    fun h => disjoint_right.mp clear hz (frontier_subset_closure (added ⟨h,away ec hz⟩))
  have pc := away ec pp
  have qc := away ec qp
  have pe := pe' p pp
  have qe := pe' q qp
  have uq : Disjoint (side C q) (side C p) :=
    disjoint_left.mpr fun z zq zp => sep (by
      rw [← same zq zp]; exact mem_connectedComponentIn qc)
  have closedSep : Disjoint (side C q) (closure U) :=
    (uq.mono_right us).closure_right (open_side ec q)
  have eqsub : side C q ⊆ Eᶜ := by
    intro z zq ze
    exact disjoint_left.mp closedSep zq
      (frontier_subset_closure (added ⟨ze,side_sub _ _ zq⟩))
  have trimmed := trimmed_side ec.1 he op bound lost pc pe (disjoint_right.mp clear pp) us
  have sepE : q ∉ side E p := fun h => sep (trimmed h).1
  have covered : P ⊆ side E p ∪ side C q := by
    intro z hz
    by_cases zp : z ∈ side C p
    · left
      by_contra outside
      have eq : side C p = side C z := connectedComponentIn_eq zp
      have mark := trimmed_side ec.1 he op bound lost (away ec hz) (pe' z hz)
        (disjoint_right.mp clear hz) (show U ⊆ side C z by rw [← eq]; exact us)
      have qz := two_of_circle he pe (pe' z hz) qe outside sepE
      exact sep (by rw [eq]; exact (mark qz).1)
    · exact Or.inr (two_of_circle ec.1 pc qc (away ec hz) sep zp)
  have excl : C ∪ E ⊆ (side E p ∪ side C q)ᶜ := by
    rintro z (zc|ze) (l|r)
    · exact side_sub _ _ (trimmed l).1 zc
    · exact side_sub _ _ r zc
    · exact side_sub _ _ l ze
    · exact eqsub r ze
  have ne : p ≠ q := fun h => sep (h ▸ mem_connectedComponentIn pc)
  exact promote_in_regions fin ec (open_side_of_circle he p) isPreconnected_connectedComponentIn
    (open_side ec q) isPreconnected_connectedComponentIn
    (uq.symm.mono_left fun _ h => (trimmed h).1) covered excl pp qp
    (mem_connectedComponentIn pe) (mem_connectedComponentIn qc)
    (round_pair_isotopic ne (round_sphere_poles ec.1 pc qc sep)
      (round_sphere_poles he pe qe sepE))

/-- In particular, replace the part A by B while keeping a common
part K outside the open disk. No separate parametrizations of the
three pieces are needed. -/
theorem arc_exchange_union {A B K : Set Y} (fin : P.Finite)
    (ec : EssentialCurve P (A ∪ K)) (he : Nonempty (↥(B ∪ K) ≃ₜ Circle))
    (op : IsOpen U) (conn : IsConnected U) (clear : Disjoint (closure U) P)
    (boundary : frontier U = A ∪ B) (miss : Disjoint U K) :
    CurveIsotopic P (A ∪ K) (B ∪ K) := by
  have off : Disjoint U (A ∪ B) := by
    rw [← boundary]
    exact disjoint_interior_frontier.mono_left op.interior_eq.ge
  refine arc_exchange fin ec he op conn clear
    (disjoint_union_right.mpr ⟨off.mono_right subset_union_left,miss⟩)
    (disjoint_union_right.mpr ⟨off.mono_right subset_union_right,miss⟩) ?_ ?_ ?_
  · rw [boundary]
    exact union_subset_union subset_union_left subset_union_left
  · rw [boundary]
    rintro z ⟨h,m⟩
    exact Or.inl (h.resolve_right (fun x => m (Or.inr x)))
  · rw [boundary]
    rintro z ⟨h,m⟩
    exact Or.inr (h.resolve_right (fun x => m (Or.inr x)))

end Surface.Bigon
end
