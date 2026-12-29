/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.Operator
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section
/-! # Neumann expansion and Fréchet variation of the nonhomogeneous equation

The actual derivative of the solution of h = μ T h + σ is the
solution of the differentiated nonhomogeneous equation, not just a
formal derivative expression. This is the operator content of
Ahlfors–Bers §5. -/
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (T : PlaneLp p →L[ℂ] PlaneLp p)

theorem resolvent_neumann (μ : Coeff) (small : ‖μ‖ * ‖T‖ < 1) :
    HasSum (fun n : ℕ => (perturbation T μ)^n) (resolvent T μ) :=
  hasSum_geom_series_inverse _ ((perturbation_norm T μ).trans_lt small)

theorem density_neumann (μ : Coeff) (σ : PlaneLp p) (small : ‖μ‖ * ‖T‖ < 1) :
    HasSum (fun n : ℕ => ((perturbation T μ)^n) σ) (density T μ σ) :=
  (ContinuousLinearMap.apply ℂ (PlaneLp p) σ).hasSum (resolvent_neumann T μ small)

theorem resolvent_zero : resolvent T 0 = 1 := by
  simp [resolvent,operator,Ring.inverse_one]

theorem density_zero (σ : PlaneLp p) : density T 0 σ = σ := by
  rw [density,resolvent_zero]
  rfl

/-- Derivative in a coefficient direction, at a fixed forcing term. -/
def coefficientDerivative (μ : Coeff) (σ : PlaneLp p) : Coeff →L[ℂ] PlaneLp p :=
  (resolvent T μ).comp ((ContinuousLinearMap.apply ℂ (PlaneLp p) (density T μ σ)).comp
    (perturbation T))

theorem coefficientDerivative_apply (μ η : Coeff) (σ : PlaneLp p) :
    coefficientDerivative T μ σ η =
      density T μ (multiplication p η (T (density T μ σ))) := rfl

theorem density_hasFDerivAt_coefficient (μ : Coeff) (σ : PlaneLp p)
    (small : ‖μ‖ * ‖T‖ < 1) :
    HasFDerivAt (fun ν => density T ν σ) (coefficientDerivative T μ σ) μ := by
  let f : Coeff → PlaneLp p := fun ν => density T ν σ
  have df : DifferentiableAt ℂ f μ :=
    (resolvent_analytic T μ small).differentiableAt.clm_apply (differentiableAt_const σ)
  let D := fderiv ℂ f μ
  have dh : HasFDerivAt f D μ := df.hasFDerivAt
  have de := ((perturbation T).hasFDerivAt.clm_apply dh).add_const σ
  have ev : ∀ᶠ ν : Coeff in 𝓝 μ, ‖ν‖ * ‖T‖ < 1 :=
    (continuous_norm.mul continuous_const).continuousAt.eventually (gt_mem_nhds small)
  have eq : f =ᶠ[𝓝 μ] fun ν => perturbation T ν (f ν) + σ := by
    filter_upwards [ev] with ν hν
    exact density_equation T ν σ hν
  have der := dh.unique (de.congr_of_eventuallyEq eq)
  apply dh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro η
  change D η = coefficientDerivative T μ σ η
  rw [coefficientDerivative_apply]
  apply density_unique T μ _ _ small
  have e := congrArg (fun L : Coeff →L[ℂ] PlaneLp p => L η) der
  exact e

/-- The derivative solves exactly the nonhomogeneous equation obtained by
differentiating the original coefficient equation. -/
theorem coefficientDerivative_equation (μ η : Coeff) (σ : PlaneLp p)
    (small : ‖μ‖ * ‖T‖ < 1) :
    coefficientDerivative T μ σ η =
      multiplication p μ (T (coefficientDerivative T μ σ η)) +
        multiplication p η (T (density T μ σ)) := by
  rw [coefficientDerivative_apply]
  exact density_equation T μ _ small

/-- When the forcing is a continuous linear function of the coefficient,
the derivative at zero is exactly that forcing map. -/
theorem density_linear_forcing_at_zero (F : Coeff →L[ℂ] PlaneLp p) :
    HasFDerivAt (fun μ => density T μ (F μ)) F 0 := by
  have b : DifferentiableAt ℂ (resolvent T) 0 :=
    (resolvent_analytic T 0 (by simp)).differentiableAt
  have d := b.hasFDerivAt.clm_apply F.hasFDerivAt
  apply d.congr_fderiv
  apply ContinuousLinearMap.ext
  intro η
  simp [resolvent_zero]

end Quasiconformal.AhlforsBers
end
