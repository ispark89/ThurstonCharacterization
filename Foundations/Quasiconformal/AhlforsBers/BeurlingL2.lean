/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.Operator
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section
/-! # The Beurling transform on L² via its Fourier multiplier

This is the L² isometry of Ahlfors–Bers (7). The multiplier is
conj(ξ)/ξ, corresponding to ∂/∂z divided by ∂/∂z̄.
The principal-value identification and Lᵖ estimates for p ≠ 2
are separate statements. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate FourierTransform
noncomputable section
namespace Quasiconformal.AhlforsBers

def beurlingSymbol (z : ℂ) : ℂ := if z = 0 then 1 else conj z / z

theorem beurlingSymbol_norm (z : ℂ) : ‖beurlingSymbol z‖ = 1 := by
  by_cases h : z = 0
  · simp [beurlingSymbol,h]
  · simp [beurlingSymbol,h,norm_ne_zero_iff.mpr h]

theorem beurlingSymbol_measurable : Measurable beurlingSymbol := by
  unfold beurlingSymbol
  exact Measurable.ite (measurableSet_singleton (0:ℂ)) measurable_const
    (Complex.continuous_conj.measurable.div measurable_id)

theorem beurlingSymbol_mem : MemLp beurlingSymbol ⊤ (volume : Measure ℂ) :=
  memLp_top_of_bound beurlingSymbol_measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun z => (beurlingSymbol_norm z).le)

def symbolCoeff : Coeff := beurlingSymbol_mem.toLp beurlingSymbol

theorem symbolCoeff_ae : symbolCoeff =ᵐ[volume] beurlingSymbol :=
  beurlingSymbol_mem.coeFn_toLp

theorem symbolCoeff_norm : ‖symbolCoeff‖ ≤ 1 := by
  apply Lp.norm_le_of_ae_bound_top zero_le_one
  filter_upwards [symbolCoeff_ae] with z e
  rw [e,beurlingSymbol_norm]

/-- Twisting by a unit-modulus measurable symbol preserves the norm. -/
theorem multiplier_norm (f : PlaneLp 2) :
    ‖multiplication 2 symbolCoeff f‖ = ‖f‖ := by
  have eq : ∀ᵐ z : ℂ, ‖multiplication 2 symbolCoeff f z‖ = ‖f z‖ := by
    filter_upwards [multiplication_ae 2 symbolCoeff f,symbolCoeff_ae] with z e b
    rw [e,b,norm_mul,beurlingSymbol_norm,one_mul]
  apply le_antisymm
  · simpa using Lp.norm_le_mul_norm_of_ae_le_mul (c := 1)
      (eq.mono fun z e => by rw [one_mul,e])
  · simpa using Lp.norm_le_mul_norm_of_ae_le_mul (c := 1)
      (eq.mono fun z e => by rw [one_mul,e])

def fourierL2 : PlaneLp 2 ≃ₗᵢ[ℂ] PlaneLp 2 :=
  Lp.fourierTransformₗᵢ ℂ ℂ

/-- The canonical Beurling transform on the plane in L². -/
def beurlingL2 : PlaneLp 2 →L[ℂ] PlaneLp 2 :=
  fourierL2.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((multiplication 2 symbolCoeff).comp fourierL2.toContinuousLinearEquiv.toContinuousLinearMap)

theorem beurlingL2_apply (f : PlaneLp 2) :
    beurlingL2 f = fourierL2.symm (multiplication 2 symbolCoeff (fourierL2 f)) := rfl

theorem beurlingL2_norm (f : PlaneLp 2) : ‖beurlingL2 f‖ = ‖f‖ := by
  rw [beurlingL2_apply,LinearIsometryEquiv.norm_map,multiplier_norm,LinearIsometryEquiv.norm_map]

theorem beurlingL2_opNorm : ‖beurlingL2‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [beurlingL2_norm,one_mul]

/-- For the concrete L² Beurling multiplier the operator equation is
solvable holomorphically on the entire open unit ball of coefficients. -/
theorem densityL2_analytic (μ : Coeff) (σ : PlaneLp 2) (small : ‖μ‖ < 1) :
    AnalyticAt ℂ (fun x : Coeff × PlaneLp 2 => density beurlingL2 x.1 x.2) (μ,σ) :=
  density_analytic beurlingL2 μ σ
    ((mul_le_mul_of_nonneg_left beurlingL2_opNorm (norm_nonneg μ)).trans_lt
      (by simpa using small))

end Quasiconformal.AhlforsBers
end
