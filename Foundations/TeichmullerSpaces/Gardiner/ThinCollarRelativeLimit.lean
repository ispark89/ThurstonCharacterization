/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.ThinCollar
public import Foundations.SurfaceTopology.Disk.AngularMeshCompletion
public import Foundations.TeichmullerSpaces.Gardiner.RelativeComposition
public import Foundations.SurfaceTopology.Disk.CircleIncidence
public import Foundations.TeichmullerSpaces.Gardiner.FiniteTypeEquicontinuity
@[expose] public section
open Set Surface Surface.Disk Surface.Annulus Surface.FiniteType Surface.Isotopy Teichmuller.Extremal
open Filter Topology Quasiconformal.Tensor
open scoped unitInterval
noncomputable section
namespace Teichmuller.Gardiner
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {M N : MarkedRiemannSurface S P} {K : ℝ}

/-- For the existing cellular decomposition in every genus it suffices
to supply the paired narrow boundary partitions in the fixed collar. -/
theorem identity_neighborhood_of_genus_narrow_boundaries (M : MarkedRiemannSurface S P)
    (fin : P.Finite) {g : ℕ} (genus : HasTopologicalGenus S g)
    (construct : ∀ (L B O : IsotopyCell S) (a : Circle × I ≃ₜ ↥(O.A \ interior L.A)),
      L.A ⊆ interior B.A → B.A ⊆ interior O.A →
      (∀ z s, (a (z,s)).val ∈ B.A ↔ s ≤ collarMid) →
      frontier B.A = annulusLevel a collarMid →
      NarrowBoundaryPartitions L B O a) :
    IdentityIsotopyNeighborhood S P := by
  obtain ⟨ι,fi,D,cv,ov,mark,G,mv,strip⟩ :=
    marked_cell_decomposition_with_incidence_of_genus M fin genus
  exact identity_isotopy_neighborhood_of_narrow_boundaries D cv ov mark fin G mv strip construct

/-- The existing analytic compactness theorem now uses only the stated
local angular boundary partition input, with the radial control discharged. -/
theorem minimum_solution_of_negative_narrow_boundaries (fin : P.Finite) (neg : Negative S P)
    {g : ℕ} (genus : HasTopologicalGenus S g)
    (construct : ∀ (L B O : IsotopyCell S) (a : Circle × I ≃ₜ ↥(O.A \ interior L.A)),
      L.A ⊆ interior B.A → B.A ⊆ interior O.A →
      (∀ z s, (a (z,s)).val ∈ B.A ↔ s ≤ collarMid) →
      frontier B.A = annulusLevel a collarMid →
      NarrowBoundaryPartitions L B O a)
    (ex : RepresentsQC M N K) : ∃ a : MarkedSolution M N, a.Extremal :=
  minimum_solution_of_negative fin neg
    (identity_neighborhood_of_genus_narrow_boundaries M fin genus construct) ex

/-- Only the elementary angular mesh construction remains: the cyclic
Jordan-sector correspondence and all gluing and control are proved. -/
theorem identity_neighborhood_of_genus_angular_meshes (M : MarkedRiemannSurface S P)
    (fin : P.Finite) {g : ℕ} (genus : HasTopologicalGenus S g)
    (construct : ∀ (L B O : IsotopyCell S) (a : Circle × I ≃ₜ ↥(O.A \ interior L.A)),
      L.A ⊆ interior B.A → B.A ⊆ interior O.A →
      (∀ z s, (a (z,s)).val ∈ B.A ↔ s ≤ collarMid) →
      frontier B.A = annulusLevel a collarMid →
      AngularMeshInput L B O a) :
    IdentityIsotopyNeighborhood S P :=
  identity_neighborhood_of_genus_narrow_boundaries M fin genus
    (fun L B O a lb bo bm mid =>
      narrow_boundaries_of_angular_meshes L B O a (construct L B O a lb bo bm mid))

theorem minimum_solution_of_negative_angular_meshes (fin : P.Finite) (neg : Negative S P)
    {g : ℕ} (genus : HasTopologicalGenus S g)
    (construct : ∀ (L B O : IsotopyCell S) (a : Circle × I ≃ₜ ↥(O.A \ interior L.A)),
      L.A ⊆ interior B.A → B.A ⊆ interior O.A →
      (∀ z s, (a (z,s)).val ∈ B.A ↔ s ≤ collarMid) →
      frontier B.A = annulusLevel a collarMid →
      AngularMeshInput L B O a)
    (ex : RepresentsQC M N K) : ∃ a : MarkedSolution M N, a.Extremal :=
  minimum_solution_of_negative fin neg
    (identity_neighborhood_of_genus_angular_meshes M fin genus construct) ex

/-- The compact-open identity neighborhood exists in every genus, with
no angular mesh, Jordan partition, or correction hypothesis. -/
theorem identity_neighborhood_of_genus (M : MarkedRiemannSurface S P)
    (fin : P.Finite) {g : ℕ} (genus : HasTopologicalGenus S g) :
    IdentityIsotopyNeighborhood S P :=
  identity_neighborhood_of_genus_angular_meshes M fin genus
    (fun L B O a _ _ bm mid => angularMeshInput_of_mid L B O a bm mid)

/-- Relative isotopy classes are closed under compact-open limits
that are homeomorphisms, for every finite genus and finite marking. -/
theorem relative_isotopy_limit_of_genus {Z : Type} [TopologicalSpace Z]
    (M : MarkedRiemannSurface S P) (fin : P.Finite) {g : ℕ}
    (genus : HasTopologicalGenus S g) (a : ℕ → S ≃ₜ Z) (h r : S ≃ₜ Z)
    (iso : ∀ n, SurfaceIsotopicRel (a n).toContinuousMap r.toContinuousMap P)
    (lim : Tendsto (fun n => (a n).toContinuousMap) atTop (𝓝 h.toContinuousMap))
    (marks : ∀ x ∈ P, h x = r x) :
    SurfaceIsotopicRel h.toContinuousMap r.toContinuousMap P :=
  relative_isotopy_limit_of_identity_neighborhood
    (identity_neighborhood_of_genus M fin genus) a h r iso lim marks

/-- The sphere certificate in Negative can also be used directly. -/
theorem identity_neighborhood_of_negative (M : MarkedRiemannSurface S P)
    (fin : P.Finite) (neg : Negative S P) : IdentityIsotopyNeighborhood S P := by
  rcases neg with ⟨sph,_⟩ | ⟨g,genus,_⟩
  · obtain ⟨D,cv,ov,mark⟩ := marked_sphere_cell_decomposition_with_incidence fin sph
    obtain ⟨G,hG,gs⟩ := (mark false).2
    exact identity_isotopy_neighborhood_of_narrow_boundaries D cv ov
      (fun i y hy => Or.inl ((mark i).1 hy)) fin G (inter_subset_left.trans hG) gs
      (fun L B O a _ _ bm mid => narrowBoundaryPartitions_of_mid L B O a bm mid)
  · exact identity_neighborhood_of_genus M fin genus

/-- Gardiner's minimum step no longer requires an isotopy hypothesis. -/
theorem minimum_solution_of_negative_finite_type (fin : P.Finite) (neg : Negative S P)
    (ex : RepresentsQC M N K) : ∃ a : MarkedSolution M N, a.Extremal :=
  minimum_solution_of_negative fin neg (identity_neighborhood_of_negative M fin neg) ex

theorem inf_is_min_of_negative_finite_type (fin : P.Finite) (neg : Negative S P)
    (ex : RepresentsQC M N K) :
    IsLeast {J : ℝ | RepresentsQC M N J} (qcInf M N) :=
  inf_is_min_of_negative fin neg (identity_neighborhood_of_negative M fin neg) ex

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

/-- The remaining existence inputs concern the initial QC map and the
intrinsic cotangent and integration theorems, not isotopy stability. -/
theorem existence_of_negative_finite_type {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (fin : P.Finite) (neg : Negative S P) (ex : RepresentsQC M N K)
    (D : Pairing (tensors M.X) Q) (triv : TrivialDirections D)
    (eq : CotangentEquality D) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h :=
  existence_of_negative fin neg (identity_neighborhood_of_negative M fin neg) ex D triv eq

end Teichmuller.Gardiner
end
