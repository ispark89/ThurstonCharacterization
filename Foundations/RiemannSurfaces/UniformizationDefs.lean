/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.FiniteType
public import Foundations.HyperbolicSurfaces.Collar.HyperbolicPlane
public import TeichmullerSpace.Uniformization

@[expose] public section
/-! # Uniformization of finite-type Riemann surfaces

The three cases of the usual uniformization theorem, classified by the
genus of the compactification and the number of removed points.
The complex plane also covers the once-punctured sphere. No closed-geodesic
existence, metric, collar or annulus statement is part of the input.
-/
open Surface Thurston Set
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Surface

namespace FiniteType
variable (S : Type) [TopologicalSpace S] (P : Set S)

/-- Type (0,0): a compact sphere, with no punctures. The explicit sphere
homeomorphism is sufficient, without computing its fundamental group. -/
def Spherical : Prop :=
  P = ∅ ∧ (Nonempty (S ≃ₜ OnePoint ℂ) ∨ HasTopologicalGenus S 0)

/-- Types (0,1), (0,2), and (1,0): the universal cover is the complex plane. -/
def Parabolic : Prop :=
  (Nonempty (S ≃ₜ OnePoint ℂ) ∧ (P.ncard = 1 ∨ P.ncard = 2)) ∨
  (∃ g : ℕ, HasTopologicalGenus S g ∧
    ((g = 0 ∧ (P.ncard = 1 ∨ P.ncard = 2)) ∨ (g = 1 ∧ P = ∅)))
end FiniteType

/-- A Riemann surface modelling the complement of the punctures. This
record consists only of a complex surface and its topological marking. -/
structure UniformizedSurface {S : Type} [TopologicalSpace S] (P : Set S) where
  X : Type
  [topology : TopologicalSpace X]
  [hausdorff : T2Space X]
  [charted : ChartedSpace ℂ X]
  [analytic : IsManifold 𝓘(ℂ) ω X]
  mark : X ≃ₜ ↥(Pᶜ)

attribute [local instance] UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic
  MarkedRiemannSurface.topology MarkedRiemannSurface.charted

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- The marking identifies the model conformally with the unmarked
open part of the specified Riemann surface. A holomorphic embedding
between Riemann surfaces has a holomorphic local inverse. -/
def UniformizedSurface.Conformal (A : UniformizedSurface P)
    (M : MarkedRiemannSurface S P) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M.f ∘ fun z : A.X => (A.mark z).val)
end Surface
