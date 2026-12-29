/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.SurfaceIntegration
public import Foundations.Quasiconformal.Tensor.SphereIntegration

@[expose] public section
open Surface Surface.FiniteType
/-! # Applications of the surface MRMT to marked classes and finite covers -/

open Surface Thurston Set
open scoped Manifold
noncomputable section
namespace Quasiconformal.Tensor

variable {S T : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
  [ConnectedSpace T] [ChartedSpace Plane T] [OrientedSurface T]
  [CompactSpace S] [CompactSpace T]

/-- One point of the graph suffices to construct the entire marked pullback.
No base complex structures or solution operators occur in the hypothesis. -/
theorem graph_total_of_one (F : MarkedCover S T) (ft : Surface.HasFiniteType T) {x : TeichmullerSpace T F.P}
    {y : TeichmullerSpace S (F.f ⁻¹' F.P)} (h : F.Graph x y)
    (t : TeichmullerSpace T F.P) : ∃! s, F.Graph t s := by
  obtain ⟨A,B,_,_,r⟩ := h
  obtain ⟨s,hs⟩ := graph_total F (integration (A.remark ∅)) (integration (B.remark ∅)) r ft t
  exact ⟨s,hs,fun _ hz => F.single_valued hz hs⟩

/-- The finite-type projection is onto, with the integration constructed above. -/
theorem integrated_surjective (A : Base S) {P : Set S} (fin : P.Finite) (ft : Surface.HasFiniteType S) :
    Function.Surjective (projection (integration A) P) :=
  projection_surjective (integration A) fin ft

end Quasiconformal.Tensor
end
