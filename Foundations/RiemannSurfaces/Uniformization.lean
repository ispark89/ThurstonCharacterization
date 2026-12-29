/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Torus
@[expose] public section
open Uniformization.Perron
open Surface Thurston Set
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Surface

attribute [local instance] UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic
  MarkedRiemannSurface.topology MarkedRiemannSurface.charted

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

theorem External.spherical_uniformization [CompactSpace S]
    (_fin : P.Finite) (M : MarkedRiemannSurface S P) (h : FiniteType.Spherical S P) :
    Uniformizable M := sphere_model M h.2

/-- Hyperbolic case of finite-type uniformization, without any geodesic
representative assertion. -/
theorem External.hyperbolic_uniformization [CompactSpace S]
    (fin : P.Finite) (neg : Surface.FiniteType.Negative S P) (M : MarkedRiemannSurface S P) :
    ∃ A : UniformizedSurface P, A.Conformal M ∧ Nonempty (Collar.Cover A.X) :=
  negative_uniformization fin M neg

/-- Parabolic case of finite-type uniformization. -/
theorem External.parabolic_uniformization [CompactSpace S]
    (_fin : P.Finite) (par : Surface.FiniteType.Parabolic S P) (M : MarkedRiemannSurface S P) :
    ∃ A : UniformizedSurface P, A.Conformal M ∧
      ∃ p : ℂ → A.X, IsCoveringMap p ∧ Function.Surjective p ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p :=
  by
    rcases par with ⟨s,k⟩|⟨g,h,(⟨rfl,k⟩|⟨rfl,e⟩)⟩
    · exact sphere_parabolic M (.inl s) k
    · exact sphere_parabolic M (.inr h) k
    · exact closed_model M e (fun Y _ _ => PlaneCovered Y)
        (torus_plane M h)

/-- Classical uniformization for finite-type surfaces: the universal
cover is the Riemann sphere in type (0,0), the plane in types (0,1),
(0,2), (1,0), and the half-plane in types with negative Euler
characteristic. We use an equivalent biholomorphism in the simply
connected compact case. The plane and half-plane coverings are
holomorphic and surjective. No geodesic representative is assumed. -/
theorem _root_.RiemannSurface.uniformization_finite_type [CompactSpace S]
    (fin : P.Finite) (M : MarkedRiemannSurface S P) :
    (Surface.FiniteType.Spherical S P → Uniformizable M) ∧
    (Surface.FiniteType.Parabolic S P → ∃ A : UniformizedSurface P, A.Conformal M ∧
      ∃ p : ℂ → A.X, IsCoveringMap p ∧ Function.Surjective p ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) ∧
    (Surface.FiniteType.Negative S P → ∃ A : UniformizedSurface P, A.Conformal M ∧
      Nonempty (Collar.Cover A.X)) :=
  ⟨External.spherical_uniformization fin M, fun h => External.parabolic_uniformization fin h M,
    fun h => External.hyperbolic_uniformization fin h M⟩

theorem _root_.RiemannSurface.uniformization_of_cases [CompactSpace S]
    (fin : P.Finite) (M : MarkedRiemannSurface S P) :
    (Surface.FiniteType.Spherical S P → Uniformizable M) ∧
    (Surface.FiniteType.Parabolic S P → ∃ A : UniformizedSurface P, A.Conformal M ∧
      ∃ p : ℂ → A.X, IsCoveringMap p ∧ Function.Surjective p ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) ∧
    (Surface.FiniteType.Negative S P → ∃ A : UniformizedSurface P, A.Conformal M ∧
      Nonempty (Collar.Cover A.X)) :=
  RiemannSurface.uniformization_finite_type fin M
end Surface
