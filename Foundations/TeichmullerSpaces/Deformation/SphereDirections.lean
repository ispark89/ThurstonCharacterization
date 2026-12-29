/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.ConditionalRealization
public import Foundations.TeichmullerSpaces.Deformation.DensityCriterion

@[expose] public section
open Surface Surface.FiniteType
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Teichmuller.Deformation

open Surface.Beltrami
open Quasiconformal.Tensor

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {A : SphereMarking S} {q : QuadraticDifferential (A.val '' P)}

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S] in
theorem cylinderLimit_of_nonzero (H : Teichmuller.Foliations.MF.Realization (A.val '' P) (Teichmuller.Foliations.MF.space (A.val '' P)))
    (fin : P.Finite) (_neg : Negative S P)
    (nz : ∃ z, z ∉ q.zeroLocus) : CylinderLimit A q := by
  obtain ⟨b,full,lim⟩ := Teichmuller.Foliations.MF.one_cylinder_density H (fin.image A.val) nz
  refine ⟨q.zeroLocus,b,q.finite_zeros nz,fun z hz e h => mt (q.at_chart e h).mpr hz,?_,?_⟩
  · intro z hz e h
    have hp : z ∉ A.val '' P := fun m => hz ((q.at_chart e h).mpr
      (q.zero_off e _ (.inr (by rwa [e.val.left_inv h]))))
    exact lim z hp e h
  · intro n
    obtain ⟨c,B,m,core,f⟩ := full n
    have ess := Essential.image c.property A.val.symm
    rw [A.val.image_symm,preimage_image_eq _ A.val.injective] at ess
    refine ⟨_,B,ess,m,?_,f⟩
    rw [image_preimage_eq _ A.val.surjective]
    exact core

variable [CompactSpace S] {M : MarkedRiemannSurface S P} {K J : ℝ} {μ : Ball Y}

/-- This condition mentions only the form of the coefficient and its projection.
It does not require a minimizing map or any estimate against competing maps. -/
def Reached (A : SphereMarking S) (M : MarkedRiemannSurface S P) : Prop :=
  ∃ (q : QuadraticDifferential (A.val '' P)) (K : ℝ) (μ : Ball Y),
    1 ≤ K ∧ (∃ z, z ∉ q.zeroLocus) ∧ TensorOf q ((K-1)/(K+1)) μ ∧
    TeichmullerSpace.mk (sphereEnd A P μ) = TeichmullerSpace.mk M

end Teichmuller.Deformation
end
