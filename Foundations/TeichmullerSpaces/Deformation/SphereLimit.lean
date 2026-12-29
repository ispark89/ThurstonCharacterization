/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.AEPath
public import Foundations.Quasiconformal.Tensor.DirectionAE
public import Foundations.TeichmullerSpaces.Extremal.StretchLimit

@[expose] public section
open Surface Surface.FiniteType
/-! # A fixed-base reduction for the marked sphere

All approximations in this file are on the original Riemann sphere.
No convergence of the deformed endpoints is included in CylinderLimit.
-/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Teichmuller.Deformation
open Surface.Beltrami
open Quasiconformal.Tensor

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {A : SphereMarking S} {k K : ℝ}

/-- The single horizontal cylinder fills up to a null set. -/
def OneCylinder (A : SphereMarking S) {P : Set S}
    (q : QuadraticDifferential (A.val '' P)) : Prop :=
  ∃ (C : Set S) (B : Cylinder (A.val '' P)), Essential P C ∧
    (Presentation.charts Y).Maximal q B ∧ CurveIsotopic (A.val '' P) B.core (A.val '' C) ∧
    (Presentation.charts Y).Almost (fun x => x ∈ B.region)

/-- Pointwise approximation of a differential at its regular points.
A finite exceptional set can include punctures and zeros. -/
def CylinderLimit (A : SphereMarking S) {P : Set S}
    (q : QuadraticDifferential (A.val '' P)) : Prop :=
  ∃ (E : Set Y) (b : ℕ → QuadraticDifferential (A.val '' P)), E.Finite ∧
    (∀ x ∉ E, ∀ e : Coordinate Y, x ∈ e.val.source → q.coeff e (e.val x) ≠ 0) ∧
    (∀ x ∉ E, ∀ e : Coordinate Y, x ∈ e.val.source →
      Tendsto (fun n => (b n).coeff e (e.val x)) atTop (𝓝 (q.coeff e (e.val x)))) ∧
    ∀ n, OneCylinder A (b n)

variable {M : MarkedRiemannSurface S P} {μ : Ball Y}
  {q : QuadraticDifferential (A.val '' P)}

def sphereEnd (A : SphereMarking S) (P : Set S) (μ : Ball Y) :=
  (deform A (affineDisk μ)).property.marked P

end Teichmuller.Deformation
end
