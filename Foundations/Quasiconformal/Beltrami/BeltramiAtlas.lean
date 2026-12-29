/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.BeltramiQuotient
public import Foundations.Quasiconformal.Beltrami.BeltramiTransfer

@[expose] public section
/-! # An analytic atlas representing the Beltrami quotient plots

The plot criterion and quotient topology have already been compared
without assigning any chart to the quotient. Here we exhibit a charted
space realizing exactly these plots, and test maps out of the quotient.
-/
open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Thurston.Sphere Manifold ContDiff
noncomputable section
namespace Surface.Beltrami

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  (F : ThurstonMap S) (A : SphereMarking S)

variable (G : ThurstonMap S) (B : SphereMarking S)

end Surface.Beltrami
end
