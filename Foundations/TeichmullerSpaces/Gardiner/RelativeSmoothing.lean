/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.MarkingTransport
public import Foundations.TeichmullerSpaces.Gardiner.SmoothPointMotion
public import Foundations.TeichmullerSpaces.Gardiner.SphereSmoothComparison

@[expose] public section
open Set Filter Topology Surface Surface.Isotopy Surface.FiniteType Surface.Disk Surface.Annulus
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner

theorem smooth_local_motions (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] :
    LocalMotions (PositiveC1 (X := X) (Z := X)) :=
  ⟨PositiveC1.refl X,fun {_ _} a b => a.trans b,fun {_} a => a.symm,
    fun {_ _} op hx => smooth_point_motion op hx⟩

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {M N : MarkedRiemannSurface S P}

theorem marking_stability (M : MarkedRiemannSurface S P)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    (R : Set S) (fin : R.Finite) : IdentityIsotopyNeighborhood S R := by
  rcases ft with sph | ⟨g,gen⟩
  · obtain ⟨D,cv,ov,mark⟩ := marked_sphere_cell_decomposition_with_incidence fin sph
    obtain ⟨G,hG,gs⟩ := (mark false).2
    exact identity_isotopy_neighborhood_of_narrow_boundaries D cv ov
      (fun i y hy => Or.inl ((mark i).1 hy)) fin G (inter_subset_left.trans hG) gs
      (fun L B O a _ _ bm mid => narrowBoundaryPartitions_of_mid L B O a bm mid)
  · exact identity_neighborhood_of_genus (M.remark R) fin gen

/-- The entire relative correction takes place by postcomposing on N
with a positive C¹ self-diffeomorphism. The original map u need only
be a homeomorphism. -/
theorem smooth_marking_correction (fin : P.Finite)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    (u : M.X ≃ₜ N.X)
    (iso : SurfaceIsotopicRel (M.f.trans u).toContinuousMap N.f.toContinuousMap ∅) :
    ∃ k : N.X ≃ₜ N.X, PositiveC1 k ∧
      SurfaceIsotopicRel (M.f.trans (u.trans k)).toContinuousMap N.f.toContinuousMap P := by
  let : CompactSpace N.X := N.f.compactSpace
  exact (smooth_local_motions N.X).finite_marking (marking_stability M ft)
    (u := M.f.trans u) (v := N.f) iso fin

/-- Relative smoothing in every genus from an unmarked representative.
The path in the premise need only be a continuous isotopy. -/
theorem relative_smoothing (fin : P.Finite)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    (u : M.X ≃ₜ N.X) (c : PositiveC1 u)
    (iso : SurfaceIsotopicRel (M.f.trans u).toContinuousMap N.f.toContinuousMap ∅) :
    ∃ v : M.X ≃ₜ N.X, PositiveC1 v ∧
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap P := by
  obtain ⟨k,hk,r⟩ := smooth_marking_correction fin ft u iso
  exact ⟨u.trans k,c.trans hk,r⟩

/-- Every point-pushing class has a positive C¹ representative. -/
theorem relative_smoothing_of_unmarked_equivalence (fin : P.Finite)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    (h : TeichEquivalent (M.remark ∅) (N.remark ∅)) :
    ∃ v : M.X ≃ₜ N.X, PositiveC1 v ∧
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap P := by
  obtain ⟨u,hu,_,iso⟩ := h
  exact relative_smoothing fin ft u (PositiveC1.of_holomorphic hu) iso

/-- Existence of an initial QC representative is unchanged on forgetting
finitely many marked points. The distortion of the correction is finite,
but need not be close to one. -/
theorem initial_qc_iff_unmarked (fin : P.Finite)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g) :
    (∃ K : ℝ, RepresentsQC M N K) ↔
    (∃ K : ℝ, RepresentsQC (M.remark ∅) (N.remark ∅) K) := by
  constructor
  · rintro ⟨K,u,hu,o,H,hH⟩
    exact ⟨K,u,hu,o,⟨H.toHomotopy,fun _ _ h => h.elim⟩,hH⟩
  · rintro ⟨K,u,hu,_,iso⟩
    let : CompactSpace N.X := N.f.compactSpace
    obtain ⟨k,hk,r⟩ := smooth_marking_correction (M := M) (N := N) fin ft u iso
    obtain ⟨L,q⟩ := ringQC_of_positiveC1 hk
    exact ⟨K * L,u.trans k,hu.trans q,Teichmuller.Hubbard.orientation_of_isotopic r N.orientation,r⟩

theorem initial_qc_of_unmarked_smoothing (fin : P.Finite)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    (u : M.X ≃ₜ N.X) (c : PositiveC1 u)
    (iso : SurfaceIsotopicRel (M.f.trans u).toContinuousMap N.f.toContinuousMap ∅) :
    ∃ K : ℝ, RepresentsQC M N K := by
  obtain ⟨v,hv,r⟩ := relative_smoothing fin ft u c iso
  exact initial_qc_of_positiveC1 v hv r

theorem initial_qc_of_unmarked_equivalence (fin : P.Finite)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    (h : TeichEquivalent (M.remark ∅) (N.remark ∅)) :
    ∃ K : ℝ, RepresentsQC M N K := by
  obtain ⟨v,hv,r⟩ := relative_smoothing_of_unmarked_equivalence (M := M) (N := N) fin ft h
  exact initial_qc_of_positiveC1 v hv r

/-- No reference map or normalized Beltrami coefficient is needed here. -/
theorem relative_smoothing_sphere (M N : MarkedRiemannSurface S P) (fin : P.Finite)
    (sph : Nonempty (S ≃ₜ OnePoint ℂ) ∨ HasTopologicalGenus S 0) :
    ∃ v : M.X ≃ₜ N.X, PositiveC1 v ∧
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap P := by
  obtain ⟨u,c,iso⟩ := unmarked_smoothing_sphere M N sph
  exact relative_smoothing fin (sph.imp_right fun h => ⟨0,h⟩) u c iso

theorem initial_qc_sphere (M N : MarkedRiemannSurface S P) (fin : P.Finite)
    (sph : Nonempty (S ≃ₜ OnePoint ℂ) ∨ HasTopologicalGenus S 0) :
    ∃ K : ℝ, RepresentsQC M N K := by
  obtain ⟨v,c,iso⟩ := relative_smoothing_sphere M N fin sph
  exact initial_qc_of_positiveC1 v c iso

end Teichmuller.Gardiner
end
