/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRelative
public import Foundations.SurfaceTopology.Epstein.EpsteinEssential
public import Foundations.TeichmullerSpaces.Extremal.EmbeddedTransfer

/-! # The topological input for cylinder transfer

Baer–Epstein applies to essential free classes before a conformal
structure, hyperbolic uniformization or geodesic model is chosen. -/
@[expose] public section
open Teichmuller.Extremal
open Set Function Topology Surface Thurston
noncomputable section
namespace Surface.FiniteType
open Curves Surface.Epstein
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

theorem core_isotopy_topological (cl : IsClosed P) : CoreIsotopy P := by
  intro _ _ _ _ sf sg i free
  exact i.trans (baer_epstein_rel cl sf sg free)

variable [ConnectedSpace S]

theorem height_transfer_topological (cl : IsClosed P)
    (M N : MarkedRiemannSurface S P) : HeightTransfer M N :=
  height_transfer_of_isotopy (core_isotopy_topological cl) M N

end Surface.FiniteType
end
#print axioms Surface.FiniteType.core_isotopy_topological
#print axioms Surface.FiniteType.height_transfer_topological
