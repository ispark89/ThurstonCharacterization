/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.IntrinsicModel
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteZeros19

@[expose] public section
open Set Filter Topology MeasureTheory Surface Surface.FiniteType
open Quasiconformal.Tensor Surface.SphereQuadratic
open scoped Manifold ContDiff BigOperators ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N : MarkedRiemannSurface S P}

variable [CompactSpace S]

def Integrates (M : MarkedRiemannSurface S P) (A : PreferredPacking M.X) : Prop :=
  ∀ η : tensors M.X, (∀ q : QuadraticDifferential (M.f '' P), A.totalTest η q = 0) →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∃ (t : ℝ) (u : MarkedSolution M M),
      0 < t ∧ t ≤ δ ∧ ‖asTensor u.μ - (t:ℂ) • η‖ ≤ t*ε

theorem existence_of_integration (fin : P.Finite) (neg : Negative S P)
    (A : PreferredPacking M.X) (cover : A.Covers) (int : Integrates M A) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  let : CompactSpace M.X := M.f.compactSpace
  let B := M.f '' P
  let : Finite B := fin.image M.f
  let := Jets.group A cover B
  let := Jets.normed A cover B
  let : FiniteDimensional ℂ (Jets.space B) := Jets.finite_dimensional B
  let : FiniteDimensional ℝ (Jets.space B) := FiniteDimensional.trans ℝ ℂ _
  let C := Jets.model A cover B
  let D := A.pairing (fin.image M.f) C
  have triv : TrivialDirections (M := M) D := by
    intro η he
    apply int η
    intro q
    let v : Jets.space B := ⟨q.coeff,q,rfl⟩
    have hv : Jets.form v = q := by
      have h : (Jets.form v).coeff = q.coeff := Jets.coeff v
      exact QuadraticDifferential.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr h
    rw [← hv]
    exact DFunLike.congr_fun he v
  obtain ⟨K,rep⟩ := initial_qc_finite_type M N fin
    (neg.imp And.left (fun ⟨g,h,_⟩ => ⟨g,h⟩))
  exact existence_of_negative_finite_type fin neg rep D triv
    (packed_cotangent_equality fin A C cover)


/-- A strictly differentiable local deformation coordinate with the
intrinsic integral as derivative gives actual curves in the marked fiber.
Surjectivity follows from the norming property of the integral. -/
theorem integrate_kernel (fin : P.Finite) (A : PreferredPacking M.X) (cover : A.Covers) :
    let B := M.f '' P
    letI : Finite B := fin.image M.f
    letI := Jets.group A cover B
    letI := Jets.normed A cover B
    letI : TopologicalSpace (Jets.space B) := (Jets.group A cover B).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : Module ℝ (Jets.space B) := (NormedSpace.complexToReal (E := Jets.space B)).toModule
    ∀ (F : tensors M.X → (Jets.space B →L[ℝ] ℝ))
      (L : tensors M.X →L[ℝ] (Jets.space B →L[ℝ] ℝ)),
    HasStrictFDerivAt F L 0 →
    (∀ η q, L η q = A.totalTest η (Jets.form q)) →
    (∀ᶠ η in 𝓝 (0 : tensors M.X), F η = F 0 →
      ∃ R : MarkedRiemannSurface S P,
        Solves (asBall η) (M.f.symm.trans R.f) ∧ TeichEquivalent R M) →
    Integrates M A := by
  intro B F L d pair fiber
  let : Finite B := fin.image M.f
  let := Jets.group A cover B
  let := Jets.normed A cover B
  let : TopologicalSpace (Jets.space B) := (Jets.group A cover B).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : Module ℝ (Jets.space B) := (NormedSpace.complexToReal (E := Jets.space B)).toModule
  let : CompactSpace M.X := M.f.compactSpace
  let : FiniteDimensional ℂ (Jets.space B) := Jets.finite_dimensional B
  let : FiniteDimensional ℝ (Jets.space B) := FiniteDimensional.trans ℝ ℂ _
  let C := Jets.model A cover B
  let D := A.pairing (fin.image M.f) C
  have eq (η : tensors M.X) : L η = D.eval η :=
    ContinuousLinearMap.ext fun q => pair η q
  have onto : Function.Surjective L := by
    intro w
    obtain ⟨η,h⟩ := D.surjective w
    exact ⟨η,(eq η).trans h⟩
  have tr := trivialDirections_of_deformation_submersion (M := M) D d onto
    (fun η h => (eq η).trans h) fiber
  intro η h
  exact tr η (ContinuousLinearMap.ext fun q => h (Jets.form q))

theorem existence_of_intrinsic_coordinates (fin : P.Finite) (neg : Negative S P) (A : PreferredPacking M.X) (cover : A.Covers) :
    let B := M.f '' P
    letI : Finite B := fin.image M.f
    letI := Jets.group A cover B
    letI := Jets.normed A cover B
    letI : TopologicalSpace (Jets.space B) := (Jets.group A cover B).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : Module ℝ (Jets.space B) := (NormedSpace.complexToReal (E := Jets.space B)).toModule
    ∀ (F : tensors M.X → (Jets.space B →L[ℝ] ℝ))
      (L : tensors M.X →L[ℝ] (Jets.space B →L[ℝ] ℝ)),
    HasStrictFDerivAt F L 0 →
    (∀ η q, L η q = A.totalTest η (Jets.form q)) →
    (∀ᶠ η in 𝓝 (0 : tensors M.X), F η = F 0 →
      ∃ R : MarkedRiemannSurface S P,
        Solves (asBall η) (M.f.symm.trans R.f) ∧ TeichEquivalent R M) →
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  intro B F L d pair fiber
  exact existence_of_integration fin neg A cover
    (integrate_kernel fin A cover F L d pair fiber)

end Teichmuller.Gardiner
end
