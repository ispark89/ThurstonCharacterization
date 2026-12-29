/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SchwarzianFiber
public import Foundations.TeichmullerSpaces.Gardiner.SurfaceCoordinate
public import Foundations.TeichmullerSpaces.Gardiner.IntrinsicIntegration
public import Foundations.TeichmullerSpaces.Gardiner.FiberIntegration

@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

namespace HyperbolicMotionData
variable (H : HyperbolicMotionData M)
open Surface.Beltrami

theorem rotate_test (A : PreferredPacking M.X) (fin : P.Finite) (η : tensors M.X) (c : ℂ) :
    letI : Finite (M.f '' P) := fin.image M.f
    ∀ q : Jets.space (M.f '' P), A.totalTest (c • η) (Jets.form q) = A.totalTest η (Jets.form (c • q)) := by
  let : Finite (M.f '' P) := fin.image M.f
  intro q
  unfold PreferredPacking.totalTest
  apply Finset.sum_congr rfl
  intro i _
  unfold PreferredPacking.test
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (η.val (localParam (A.center i))))] with z hz
  rw [Jets.coeff q,Jets.coeff (c • q)]
  change -(((c • η.val (localParam (A.center i)) : Planar) z) * q.val (A.coord i) z).re =
    -(η.val (localParam (A.center i)) z * (c * q.val (A.coord i) z)).re
  rw [hz,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm]

def Recovery : Prop := ∀ᶠ μ : tensors M.X in 𝓝 0, ∃ ξ : tensors M.X,
  ∀ z ∈ lowerDomain, H.bers μ z = fderiv ℂ (fun v : tensors M.X => H.bers v z) 0 ξ

def Descent : Prop := ∀ᶠ μ : tensors M.X in 𝓝 0,
  EqOn (H.motion μ) id (closure lowerDomain) → classMap M μ = classMap M 0

variable [CompactSpace S]
theorem integrates_of_recovery (fin : P.Finite) (A : PreferredPacking M.X) (cov : A.Covers)
    (recov : H.Recovery) (desc : H.Descent) : Integrates M A := by
  let B := M.f '' P
  let : Finite B := fin.image M.f
  let := Jets.group A cov B
  let := Jets.normed A cov B
  let : TopologicalSpace (Jets.space B) := (Jets.group A cov B).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : Module ℝ (Jets.space B) := (NormedSpace.complexToReal (E := Jets.space B)).toModule
  let : CompactSpace M.X := M.f.compactSpace
  let : FiniteDimensional ℂ (Jets.space B) := Jets.finite_dimensional B
  let : FiniteDimensional ℝ (Jets.space B) := FiniteDimensional.trans ℝ ℂ _
  let C := Jets.model A cov B
  let D := A.pairing (fin.image M.f) C
  let W := {z : ℂ // z.im < 0} × ℂ
  let q (p : W) := p.2 • H.bersJet fin p.1.val p.1.property
  obtain ⟨n,j,ind,sp⟩ := finite_independent_generators q
  let T (p : W) := fderiv ℂ (fun v : tensors M.X => H.bers v p.1.val) 0
  let L := ContinuousLinearMap.pi (fun i : Fin n => (Real.pi/6) •
    (Complex.reCLM.comp (((j i).2 • T (j i)).restrictScalars ℝ)))
  let F (η : tensors M.X) (i : Fin n) := (Real.pi/6)*((j i).2 * H.bers η (j i).1.val).re
  have d : HasStrictFDerivAt F L 0 := by
    apply hasStrictFDerivAt_pi.mpr
    intro i
    have a := ((H.bers_analytic 0 (by simp) (j i).1.val (j i).1.property).hasStrictFDerivAt.const_smul
      (j i).2).restrictScalars ℝ
    exact (Complex.reCLM.hasStrictFDerivAt.comp 0 a).const_smul (Real.pi/6)
  have pair (η : tensors M.X) (p : W) :
      (Real.pi/6)*(p.2 * T p η).re = D.eval η (q p) := by
    change _ = A.totalTest η (Jets.form (p.2 • H.bersJet fin p.1.val p.1.property))
    rw [← rotate_test A fin η p.2 _,H.bersJet_form,← smul_eq_mul p.2,← map_smul]
    unfold T
    rw [H.bers_pairing_intrinsic fin A cov _ _ p.1.property]
    field_simp [Real.pi_ne_zero]
  have lp (η : tensors M.X) (i : Fin n) : L η i = D.eval η (q (j i)) := pair η (j i)
  have onto : Surjective L := by
    intro v
    obtain ⟨η,e⟩ := D.eval_family_surjective _ ind v
    exact ⟨η,(funext (lp η)).trans e⟩
  have ker (η : tensors M.X) (e : D.eval η = 0) : L η = 0 := by
    funext i
    rw [lp,e]
    rfl
  have small : ∀ᶠ μ : tensors M.X in 𝓝 0, ‖μ‖ < 1 :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp)))
  have fiber : ∀ᶠ μ : tensors M.X in 𝓝 0, F μ = F 0 →
      ∃ u : MarkedSolution M M, asTensor u.μ = μ := by
    filter_upwards [small,recov,desc] with μ sm recμ down
    obtain ⟨ξ,hξ⟩ := recμ
    intro e
    apply (classMap_fiber M sm).mp
    apply down
    apply (H.bers_zero_iff sm).mp
    have le : Submodule.span ℝ (range (q ∘ j)) ≤ LinearMap.ker (D.eval ξ).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change D.eval ξ (q (j i)) = 0
      rw [← pair]
      have hi := congrFun e i
      unfold F at hi
      rw [hξ _ (j i).1.property,(H.bers_zero_iff (η := 0) (by simp)).mpr
        (by rw [H.motion_zero]; exact Set.eqOn_refl _ _) _ (j i).1.property,mul_zero,
        Complex.zero_re,mul_zero] at hi
      exact hi
    rw [sp] at le
    intro z hz
    have zero (c : ℂ) : (c * H.bers μ z).re = 0 := by
      let p : W := (⟨z,hz⟩,c)
      have eq : D.eval ξ (q p) = 0 := le (Submodule.subset_span (mem_range_self p))
      rw [hξ z hz]
      exact (mul_eq_zero.mp ((pair ξ p).trans eq)).resolve_left (by positivity)
    apply Complex.ext
    · simpa using zero 1
    · simpa using zero Complex.I
  have tr := trivialDirections_of_submersion (M := M) D d onto ker fiber
  intro η h
  exact tr η (ContinuousLinearMap.ext fun v => h (Jets.form v))

theorem existence_of_recovery (N : MarkedRiemannSurface S P) (fin : P.Finite)
    (neg : Negative S P) (A : PreferredPacking M.X) (cov : A.Covers)
    (recov : H.Recovery) (desc : H.Descent) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h :=
  existence_of_integration fin neg A cov (H.integrates_of_recovery fin A cov recov desc)

end HyperbolicMotionData
end Teichmuller.Gardiner
end
