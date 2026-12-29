/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.SphereDirections
public import Foundations.TeichmullerSpaces.Foliations.CommonTransversal
public import TeichmullerSpace.Uniformization

@[expose] public section
open Teichmuller.Extremal Surface Surface.FiniteType
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Teichmuller.Deformation

/-- A realization on the multicurve completion and topological assumptions
on twists suffice for the approximation statement. -/
theorem _root_.Surface.FiniteType.Teichmuller.Foliations.MF.density_from_multicurves {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {P : Set X}
    (H : Teichmuller.Foliations.MF.Realization P (closure (insert 0 (Teichmuller.Foliations.MF.multi P))))
    (tw : Teichmuller.Foliations.MF.PositiveTwists P) (conn : Teichmuller.Foliations.MF.CrossingConnected P)
    (fin : P.Finite)
    {q : QuadraticDifferential P} (nz : ∃ z, z ∉ q.zeroLocus) : Teichmuller.Foliations.MF.Approximable q :=
  Teichmuller.Foliations.MF.via_multitwists H (tw.estimate conn) fin nz

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {M N : MarkedRiemannSurface S P}

/-- This is exactly the missing coverage statement for a normalized base.
Only distinct marked classes are requested, including when Q has rank zero. -/
def CoversDirections (A : SphereMarking S) (P : Set S) : Prop :=
  ∀ R : MarkedRiemannSurface S P,
    ¬ TeichEquivalent R (A.property.marked P) → Reached A R

end Teichmuller.Deformation
end
