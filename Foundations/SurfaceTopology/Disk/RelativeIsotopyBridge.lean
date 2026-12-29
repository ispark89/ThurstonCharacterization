/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.CellularEdgeCompletion
public import Foundations.TeichmullerSpaces.Gardiner.RelativeLimit

@[expose] public section
open Set Function Metric Topology Filter Surface
open scoped unitInterval
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace Plane S] {P : Set S}

omit [T2Space S] [CompactSpace S] [ChartedSpace Plane S] in
/-- Fixed vertex neighborhoods contain suitably enlarged end pieces
of every incident edge, with strictly positive parameters. -/
theorem IncidentSkeleton.end_pieces_in_vertex_neighborhoods {G : Set S}
    (K : IncidentSkeleton G) (inner : K.V → IsotopyCell S)
    (vin : ∀ i, i.val ∈ interior (inner i).A) :
    ∃ δ η : K.κ → ℝ, (∀ i, 0 < δ i) ∧ (∀ i, δ i < 1/2) ∧
      (∀ i, 0 < η i) ∧
      ∀ i, edgeEndPieces (K.a i) (δ i+η i) ⊆ ⋃ j, (inner j).A := by
  classical
  have locEnd (i : K.κ) :
      ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      (∀ t : I, t.val ≤ ε+ε → K.a i t ∈ (inner ⟨K.x i,(K.endpoints i).1⟩).A) ∧
      ∀ t : I, 1-(ε+ε) ≤ t.val → K.a i t ∈ (inner ⟨K.y i,(K.endpoints i).2⟩).A := by
    let p : K.V := ⟨K.x i,(K.endpoints i).1⟩
    let q : K.V := ⟨K.y i,(K.endpoints i).2⟩
    have p0 : K.a i 0 ∈ interior (inner p).A := (K.a i).source.symm ▸ vin p
    have q1 : K.a i 1 ∈ interior (inner q).A := (K.a i).target.symm ▸ vin q
    obtain ⟨r,rp,rs⟩ := Metric.mem_nhds_iff.mp
      ((K.a i).continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds p0))
    obtain ⟨s,sp,ss⟩ := Metric.mem_nhds_iff.mp
      ((K.a i).continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds q1))
    let ε := min (min r s) 1 / 4
    have ep : 0 < ε := div_pos (lt_min (lt_min rp sp) zero_lt_one) (by norm_num)
    have er : ε+ε < r := by dsimp [ε]; linarith [min_le_left (min r s) (1:ℝ),min_le_left r s]
    have es : ε+ε < s := by dsimp [ε]; linarith [min_le_left (min r s) (1:ℝ),min_le_right r s]
    refine ⟨ε,ep,by dsimp [ε]; linarith [min_le_right (min r s) (1:ℝ)],?_,?_⟩
    · intro t ht
      apply interior_subset
      apply rs
      rw [mem_ball,Subtype.dist_eq,Real.dist_eq]
      change |t.val-0| < r
      rw [sub_zero,abs_of_nonneg t.property.1]
      exact ht.trans_lt er
    · intro t ht
      apply interior_subset
      apply ss
      rw [mem_ball,Subtype.dist_eq,Real.dist_eq]
      change |t.val-1| < s
      rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]
      linarith
  choose ε ep el l r using locEnd
  refine ⟨ε,ε,ep,el,ep,?_⟩
  intro i x hx
  obtain ⟨t,ht,rfl⟩ := hx
  rcases ht with ht|ht
  · exact mem_iUnion.mpr ⟨⟨K.x i,(K.endpoints i).1⟩,l i t ht⟩
  · exact mem_iUnion.mpr ⟨⟨K.y i,(K.endpoints i).2⟩,r i t ht⟩

/-- The precise final input is controlled correction on PREASSIGNED
vertex neighborhoods: those neighborhoods stay fixed while the
target compact-open neighborhood varies. With that input, the
general identity-isotopy neighborhood follows from the now-complete
edge and face steps. This is an implication, not a new axiom. -/
theorem identity_isotopy_neighborhood_of_fixed_vertex_control {ι : Type} [Finite ι]
    (D : ι → IsotopyCell S)
    (cover : ∀ x : S, ∃ i, x ∈ (D i).A)
    (overlap : ∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A)
    (cellmark : ∀ i (z : (D i).A), z.val ∈ P →
      z.val ∈ frontier (D i).A ∨ (D i).e.symm z = diskCenter)
    (fin : P.Finite)
    (K : IncidentSkeleton (⋃ i, frontier (D i).A))
    (markV : P ∩ (⋃ i, frontier (D i).A) ⊆ K.V)
    (strip : K.HasEdgeStrips)
    (inner : K.V → IsotopyCell S) (vin : ∀ i, i.val ∈ interior (inner i).A)
    (control : ∀ N : Set C(S,S), N ∈ 𝓝 (Homeomorph.refl S).toContinuousMap →
      ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
        ∀ h : S ≃ₜ S, h.toContinuousMap = g → (∀ x ∈ P, h x = x) →
        ∃ k : S ≃ₜ S, SurfaceIsotopicRel h.toContinuousMap k.toContinuousMap P ∧
          (∀ x ∈ P, k x = x) ∧ (∀ i x, x ∈ (inner i).A → k x = x) ∧
          k.toContinuousMap ∈ N) :
    Surface.Isotopy.IdentityIsotopyNeighborhood S P := by
  obtain ⟨δ,η,dp,dl,ep,ends⟩ := K.end_pieces_in_vertex_neighborhoods inner vin
  let N : Set C(S,S) := {g | ∀ h : S ≃ₜ S, h.toContinuousMap = g →
    (∀ x ∈ P, h x = x) → (∀ x ∈ K.V, h x = x) →
    (∀ i x, x ∈ edgeEndPieces (K.a i) (δ i+η i) → h x = x) →
    SurfaceIsotopicRel h.toContinuousMap (Homeomorph.refl S).toContinuousMap P}
  have nh : N ∈ 𝓝 (Homeomorph.refl S).toContinuousMap :=
    cellular_edge_completion D cover overlap cellmark fin K markV strip δ η dp dl ep
  have ev := control N nh
  refine ⟨_,ev,?_⟩
  intro h hh hp
  obtain ⟨k,ki,kp,kfix,kn⟩ := hh h rfl hp
  apply ki.trans
  exact kn k rfl kp
    (fun x hx => kfix ⟨x,hx⟩ x (interior_subset (vin ⟨x,hx⟩)))
    (fun i x hx => by obtain ⟨j,hj⟩ := mem_iUnion.mp (ends i hx); exact kfix j x hj)

end Surface.Disk
end
