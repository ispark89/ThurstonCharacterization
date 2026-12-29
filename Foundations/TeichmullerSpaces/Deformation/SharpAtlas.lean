/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.SurfaceProjection
public import Foundations.Quasiconformal.Tensor.SharpDilatation
public import Foundations.Quasiconformal.Tensor.SphereBase
public import Foundations.TeichmullerSpaces.Deformation.AtlasCriteria

@[expose] public section
open Surface Surface.FiniteType
/-! # The sphere atlas from normalized solutions and the strip inequality -/
open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Teichmuller.Deformation
open Surface.Beltrami
theorem solution_ring (μ : Disk) :
    RingQC ((1+‖μ.val‖)/(1-‖μ.val‖)) (solution μ).val :=
  SphereQuadratic.RingQC.toFT (Surface.Beltrami.solution_dilatation μ).1

theorem small_distortion : SmallDistortion := small_of_dilatation solution_ring

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

end Teichmuller.Deformation
end
