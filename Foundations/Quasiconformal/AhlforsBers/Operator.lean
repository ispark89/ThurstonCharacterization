/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section
/-! # The operator part of Ahlfors–Bers §§2, 5

The nonhomogeneous equation for h = ∂̄u is
h = μ T h + σ. Here T is a bounded complex-linear operator on Lᵖ.
The inversion, uniqueness, and Banach-space analytic dependence of
this equation are proved without any singular-integral assumptions
other than the explicit operator norm bound. Identifying T with the
Beurling operator and reconstructing u are separate analytic tasks. -/
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

abbrev Coeff : Type := Lp ℂ ⊤ (volume : Measure ℂ)
abbrev PlaneLp (p : ℝ≥0∞) : Type := Lp ℂ p (volume : Measure ℂ)

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Multiplication L∞ × Lᵖ → Lᵖ using mathlib's Hölder map. -/
def multiplication : Coeff →L[ℂ] PlaneLp p →L[ℂ] PlaneLp p :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ p p

theorem multiplication_ae (μ : Coeff) (h : PlaneLp p) :
    multiplication p μ h =ᵐ[volume] fun z : ℂ => μ z * h z :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := p) μ h

theorem multiplication_norm (μ : Coeff) :
    ‖multiplication p μ‖ ≤ ‖μ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ)
  intro h
  have b := (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r := p) μ h
  exact b.trans (by
    calc
      ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖μ‖ * ‖h‖ ≤ 1 * ‖μ‖ * ‖h‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.opNorm_mul_le ℂ ℂ) (norm_nonneg μ)) (norm_nonneg h)
      _ = _ := by rw [one_mul])

variable {p}

/-- Mμ T depends complex-linearly and continuously on μ. -/
def perturbation (T : PlaneLp p →L[ℂ] PlaneLp p) :
    Coeff →L[ℂ] PlaneLp p →L[ℂ] PlaneLp p :=
  ((ContinuousLinearMap.compL ℂ (PlaneLp p) (PlaneLp p) (PlaneLp p)).flip T).comp
    (multiplication p)

theorem perturbation_apply (T : PlaneLp p →L[ℂ] PlaneLp p) (μ : Coeff) (h : PlaneLp p) :
    perturbation T μ h = multiplication p μ (T h) := rfl

theorem perturbation_norm (T : PlaneLp p →L[ℂ] PlaneLp p) (μ : Coeff) :
    ‖perturbation T μ‖ ≤ ‖μ‖ * ‖T‖ :=
  (ContinuousLinearMap.opNorm_comp_le (multiplication p μ) T).trans
    (mul_le_mul_of_nonneg_right (multiplication_norm p μ) (norm_nonneg T))

variable (T : PlaneLp p →L[ℂ] PlaneLp p)

def operator (μ : Coeff) : PlaneLp p →L[ℂ] PlaneLp p := 1 - perturbation T μ

theorem operator_isUnit (μ : Coeff) (small : ‖μ‖ * ‖T‖ < 1) :
    IsUnit (operator T μ) :=
  isUnit_one_sub_of_norm_lt_one ((perturbation_norm T μ).trans_lt small)

/-- The Neumann inverse in the Banach algebra of bounded operators. -/
def resolvent (μ : Coeff) : PlaneLp p →L[ℂ] PlaneLp p :=
  Ring.inverse (operator T μ)

def density (μ : Coeff) (σ : PlaneLp p) : PlaneLp p := resolvent T μ σ

theorem operator_resolvent (μ : Coeff) (small : ‖μ‖ * ‖T‖ < 1) :
    operator T μ * resolvent T μ = 1 :=
  Ring.mul_inverse_cancel _ (operator_isUnit T μ small)

theorem resolvent_operator (μ : Coeff) (small : ‖μ‖ * ‖T‖ < 1) :
    resolvent T μ * operator T μ = 1 :=
  Ring.inverse_mul_cancel _ (operator_isUnit T μ small)

theorem density_equation (μ : Coeff) (σ : PlaneLp p) (small : ‖μ‖ * ‖T‖ < 1) :
    density T μ σ = multiplication p μ (T (density T μ σ)) + σ := by
  have e := congrArg (fun A : PlaneLp p →L[ℂ] PlaneLp p => A σ)
    (operator_resolvent T μ small)
  change density T μ σ - multiplication p μ (T (density T μ σ)) = σ at e
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

theorem density_unique (μ : Coeff) (σ h : PlaneLp p) (small : ‖μ‖ * ‖T‖ < 1)
    (eq : h = multiplication p μ (T h) + σ) :
    h = density T μ σ := by
  have e : operator T μ h = σ := by
    change h - multiplication p μ (T h) = σ
    calc
      h - multiplication p μ (T h) =
          multiplication p μ (T h) + σ - multiplication p μ (T h) :=
        congrArg (fun x => x - multiplication p μ (T h)) eq
      _ = σ := add_sub_cancel_left _ _
  have v := congrArg (fun A : PlaneLp p →L[ℂ] PlaneLp p => A h)
    (resolvent_operator T μ small)
  change resolvent T μ (operator T μ h) = h at v
  rw [e] at v
  exact v.symm

/-- First half of Ahlfors–Bers' analytic-parameter theorem: the
operator inverse is analytic on the entire contraction region. -/
theorem resolvent_analytic (μ : Coeff) (small : ‖μ‖ * ‖T‖ < 1) :
    AnalyticAt ℂ (resolvent T) μ := by
  have a : AnalyticAt ℂ (operator T) μ :=
    (analyticAt_const (v := (1 : PlaneLp p →L[ℂ] PlaneLp p))).sub
      ((perturbation T).analyticAt μ)
  exact (analyticOnNhd_inverse (𝕜 := ℂ) _ (operator_isUnit T μ small)).comp a

/-- Joint holomorphic dependence on the coefficient and inhomogeneous
term, with values in the full Lᵖ Banach space. -/
theorem density_analytic (μ : Coeff) (σ : PlaneLp p) (small : ‖μ‖ * ‖T‖ < 1) :
    AnalyticAt ℂ (fun x : Coeff × PlaneLp p => density T x.1 x.2) (μ,σ) := by
  have a : AnalyticAt ℂ (fun x : Coeff × PlaneLp p => resolvent T x.1) (μ,σ) :=
    AnalyticAt.comp (g := resolvent T) (f := fun x : Coeff × PlaneLp p => x.1)
      (resolvent_analytic T μ small) analyticAt_fst
  exact AnalyticAt.comp
    (g := fun y : (PlaneLp p →L[ℂ] PlaneLp p) × PlaneLp p => y.1 y.2)
    (f := fun x : Coeff × PlaneLp p => (resolvent T x.1, x.2))
    ((ContinuousLinearMap.apply ℂ (PlaneLp p)).flip.analyticAt_bilinear
      (resolvent T μ, σ)) (a.prod analyticAt_snd)

theorem density_analyticOn :
    AnalyticOnNhd ℂ (fun x : Coeff × PlaneLp p => density T x.1 x.2)
      {x | ‖x.1‖ * ‖T‖ < 1} :=
  fun x hx => density_analytic T x.1 x.2 hx

end Quasiconformal.AhlforsBers
end
