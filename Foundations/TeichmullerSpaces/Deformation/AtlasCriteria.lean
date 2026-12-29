/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.BersAtlas
public import Foundations.TeichmullerSpaces.Deformation.ProjectionContinuity
public import Foundations.TeichmullerSpaces.Deformation.SphereProjectionAtlas

@[expose] public section
open Surface Surface.FiniteType
/-! # Sufficient conditions for the atlas, independent of the atlas axiom -/
open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Teichmuller.Deformation

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

/-- A global coordinate on an open subset of the model suffices for any
positive genus. This also handles period coordinates for an unmarked torus. -/
theorem atlas_of_open_coordinate [Nonempty (TeichmullerSpace S P)] (fin : P.Finite) (ft : Surface.HasFiniteType S) {g : ℕ} (pos : g ≠ 0)
    (p : TeichmullerSpace S P → Model g P)
    (op : letI := metric fin ft; IsOpenEmbedding p) :
    letI := metric fin ft
    ∃ A : ChartedSpace (Model g P) (TeichmullerSpace S P),
      letI := A
      IsManifold 𝓘(ℂ,Model g P) ω (TeichmullerSpace S P) ∧ Preferred g fin ft A := by
  let := metric fin ft
  let e := op.toOpenPartialHomeomorph p
  let A : ChartedSpace (Model g P) (TeichmullerSpace S P) := {
    atlas := {e}
    chartAt := fun _ => e
    mem_chart_source := fun _ => trivial
    chart_mem_atlas := fun _ => rfl }
  exact ⟨selectedCharts A,analytic_of_chart_agreement A (fun _ _ _ _ _ => rfl),
    fun hz => (pos hz).elim⟩

end Teichmuller.Deformation
end
