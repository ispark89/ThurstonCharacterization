/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Asymptotic
public import Foundations.TeichmullerSpaces.CompatibleModels

@[expose] public section
/-! # Realizing a single marked hyperbolic surface -/
open Surface Thurston Set
open scoped Manifold ContDiff
open Surface.Collar
noncomputable section
namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- A realization of one marked surface, with the length formula derived
from the cyclic strip. -/
theorem geodesic_model (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hp : 3 ≤ P.ncard) (x : TeichmullerSpace S P) :
    Nonempty (GeodesicModel x) := by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  obtain ⟨A,ca⟩ := External.punctured_uniformization sphere fin hp M
  exact ⟨A.model sphere fin ca⟩

end Surface
end
