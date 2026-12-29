/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.CyclicMaximum
public import Foundations.HyperbolicSurfaces.Representatives.SphereStraightening

@[expose] public section
open HyperbolicSurface.Representatives Teichmuller.Extremal
/-! # Geodesic models of finitely punctured spheres -/
open Surface Thurston Set Function
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface
open Collar Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] in
theorem HasStraightening.of_sphere (sphere : Nonempty (S ≃ₜ OnePoint ℂ)) :
    HasStraightening S :=
  ⟨fun {_} fin A D => HyperbolicSurface.Representatives.sphere_straightens sphere.some fin A D⟩

/-- The sphere hypothesis supplies compactness and the Euler test here. -/
theorem External.punctured_uniformization (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hp : 3 ≤ P.ncard) (M : MarkedRiemannSurface S P) :
    ∃ A : Punctured P, A.Conformal M := by
  let := HasStraightening.of_sphere sphere
  let := sphere.some.symm.compactSpace
  exact External.finite_uniformization fin (Or.inl ⟨sphere,hp⟩) M

theorem External.simple_cyclic_cover (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hp : 3 ≤ P.ncard) {C : Set S} (hc : EssentialCurve P C)
    (e : Circle ≃ₜ C) (x : TeichmullerSpace S P) :
    ∃ h : ℝ, 0 < h ∧ IsGreatest (loopHeights x (traverse e)) h ∧
      IsGreatest {k : ℝ | ∃ M : MarkedRiemannSurface S P,
        TeichmullerSpace.mk M = x ∧ RepresentsCylinder M C false k} h := by
  let := HasStraightening.of_sphere sphere
  let := sphere.some.symm.compactSpace
  exact Surface.FiniteType.simple_cyclic_cover fin (Or.inl ⟨sphere,hp⟩) ((Surface.FiniteType.essential_sphere sphere).mpr hc) e x

end Surface
end
