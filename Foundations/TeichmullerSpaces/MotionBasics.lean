/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Foundations.TeichmullerSpaces.Geometry
public import Foundations.TeichmullerSpaces.IterationBasics

@[expose] public section
/-!
# Douady–Hubbard §2 (pp. 267–269)

The underlying points and pullback are the actual v3 isotopy quotient
and `ThurstonMap.sigma`. The normalized sphere charts are local inverses of marked-point normalization,
including a fixed ordering of the labels. We use complex differentiability
to express holomorphicity. A local motion criterion for this structure
and Beltrami pullback followed by forgetting give Proposition 2.1(a).
No contraction statement is built into the atlas.
-/

open Surface Thurston Thurston.Sphere Filter Topology
open scoped Manifold ContDiff Thurston.Sphere

namespace Surface
variable {S T : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
  [ConnectedSpace T] [ChartedSpace Plane T] [OrientedSurface T] [CompactSpace T]

def TeichHolomorphic (F : ThurstonMap S) (G : ThurstonMap T)
    (u : TeichmullerSpace S F.P → TeichmullerSpace T G.P) : Prop :=
  letI := teichMetric F
  letI := teichMetric G
  letI := teichAtlas F
  letI := teichAtlas G
  MDifferentiable 𝓘(ℂ, LabelSpace F) 𝓘(ℂ, LabelSpace G) u

end Surface
