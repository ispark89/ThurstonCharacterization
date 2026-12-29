/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Geometry

@[expose] public section
/-! # Optional extensions of the normalized atlas beyond the sphere -/
open Surface Thurston Set
open scoped Manifold
open Thurston.Sphere
open scoped ContDiff Thurston.Sphere
namespace Surface
variable {S : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]

end Surface
