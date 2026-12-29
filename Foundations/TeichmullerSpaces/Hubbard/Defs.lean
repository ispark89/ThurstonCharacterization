/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.DirectionAE
public import Foundations.Quasiconformal.Tensor.SurfaceEquation

@[expose] public section
/-! # Teichmüller maps of marked surfaces

The surface is a compactification with a finite marked set. All isotopies
fix the labelled points relative to the markings. Dilatation is tested in both directions
by ring domains, as in the geometric definition of quasiconformality. The Teichmüller direction is specified by its Beltrami tensor.
-/
open Surface Surface.FiniteType Thurston Set
open scoped Manifold
noncomputable section
namespace Surface
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- A Teichmüller map of dilatation K between marked surfaces.
The conformal case allows zero-dimensional Teichmüller spaces.
In the nonconformal case the unit-area differential q has at most simple
poles at the marks. In the convention of `Quasiconformal.Tensor.TensorOf` the coefficient
is −k conjugate(q)/|q|, with k = (K−1)/(K+1), so the vertical direction
is stretched relative to the horizontal one. Replacing q by −q gives
the convention of a horizontal stretch. -/
def _root_.Surface.FiniteType.TeichmullerMap (M N : MarkedRiemannSurface S P) (K : ℝ)
    (h : M.X ≃ₜ N.X) : Prop :=
  IsOrientationPreservingMarking (M.f.trans h) ∧
  SurfaceIsotopicRel (M.f.trans h).toContinuousMap N.f.toContinuousMap P ∧
  RingQC K h ∧ RingQC K h.symm ∧
  ((K = 1 ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm) ∨
    (1 < K ∧ ∃ (q : QuadraticDifferential (M.f '' P)) (μ : Quasiconformal.Tensor.Ball M.X),
      q.area univ = 1 ∧ Quasiconformal.Tensor.TensorOf q ((K-1)/(K+1)) μ ∧ Quasiconformal.Tensor.Solves μ h))

end Surface
end
