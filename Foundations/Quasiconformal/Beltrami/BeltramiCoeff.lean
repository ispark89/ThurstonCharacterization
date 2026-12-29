/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.BeltramiNull
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Thurston.Sphere OnePoint Manifold

noncomputable section

namespace Surface.Beltrami

open SphereQuadratic

/-- Beltrami differentials in the affine chart, modulo planar null sets. -/
abbrev Coeff : Type := Lp ℂ ⊤ (volume : Measure ℂ)

theorem ae_bound (μ : Coeff) : ∀ᵐ z : ℂ, ‖μ z‖ ≤ ‖μ‖ := by
  filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := ⇑μ)] with z hz
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable μ)] at hz
  rw [Lp.norm_def]
  simpa using ENNReal.toReal_mono (Lp.eLpNorm_ne_top μ) hz

variable {R : Y → Y}
variable (qn : QuasiMeasurePreserving (affine R) volume volume)
variable (md : Measurable (fun z : ℂ => localDeriv R ↑z))

include qn in
theorem pull_bound (μ : Coeff) : ∀ᵐ z : ℂ, ‖beltramiPull R μ z‖ ≤ ‖μ‖ := by
  filter_upwards [qn.ae (ae_bound μ)] with z hz
  rw [beltramiPull, norm_div, norm_mul, Complex.norm_conj, mul_div_assoc]
  by_cases h : localDeriv R ↑z = 0
  · simp [h]
  rw [div_self (norm_ne_zero_iff.mpr h), mul_one]
  exact hz

include qn md in
theorem pull_memLp (μ : Coeff) : MemLp (beltramiPull R μ) ⊤ volume := by
  have mr := qn.aemeasurable
  have mm := (Lp.stronglyMeasurable μ).measurable
  refine memLp_top_of_bound ?_ ‖μ‖ (pull_bound qn μ)
  apply AEMeasurable.aestronglyMeasurable
  have mc := Complex.continuous_conj.measurable.comp md
  exact ((mm.comp_aemeasurable mr).mul mc.aemeasurable).div md.aemeasurable

def pullFun (μ : Coeff) : Coeff :=
  (pull_memLp qn md μ).toLp _

theorem pullFun_ae (μ : Coeff) :
    ⇑(pullFun qn md μ) =ᵐ[volume] beltramiPull R μ :=
  (pull_memLp qn md μ).coeFn_toLp

def pullLinear : Coeff →ₗ[ℂ] Coeff where
  toFun := pullFun qn md
  map_add' μ ν := by
    apply Lp.ext
    filter_upwards [pullFun_ae qn md (μ + ν), Lp.coeFn_add (pullFun qn md μ)
      (pullFun qn md ν), pullFun_ae qn md μ, pullFun_ae qn md ν,
      qn.ae (Lp.coeFn_add μ ν)] with z h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, Pi.add_apply, h₃, h₄, beltramiPull, h₅, add_mul, add_div]
  map_smul' c μ := by
    apply Lp.ext
    filter_upwards [pullFun_ae qn md (c • μ), Lp.coeFn_smul c (pullFun qn md μ),
      pullFun_ae qn md μ, qn.ae (Lp.coeFn_smul c μ)] with z h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃, beltramiPull, h₄, smul_eq_mul,
      mul_assoc, div_eq_mul_inv]

theorem pullLinear_bound (μ : Coeff) : ‖pullLinear qn md μ‖ ≤ ‖μ‖ := by
  apply Lp.norm_le_of_ae_bound_top (norm_nonneg μ)
  filter_upwards [pullFun_ae qn md μ, pull_bound qn μ] with z hz hb
  change ‖pullFun qn md μ z‖ ≤ ‖μ‖
  rwa [hz]


variable (r : RationalOnSphere R) (fin : ∀ w, (R ⁻¹' {w}).Finite)

/-- Pullback of Beltrami differentials by a finite holomorphic map. -/
def pull : Coeff →L[ℂ] Coeff :=
  (pullLinear (nonsingular r fin) (measurable_deriv r fin)).mkContinuous 1 (fun μ => by
    rw [one_mul]
    exact pullLinear_bound _ _ μ)

theorem pull_ae (μ : Coeff) : ⇑(pull r fin μ) =ᵐ[volume] beltramiPull R μ :=
  pullFun_ae (nonsingular r fin) (measurable_deriv r fin) μ

theorem norm_pull_le (μ : Coeff) : ‖pull r fin μ‖ ≤ ‖μ‖ :=
  pullLinear_bound (nonsingular r fin) (measurable_deriv r fin) μ

theorem pull_ball : MapsTo (pull r fin) (Metric.ball 0 1) (Metric.ball 0 1) :=
  fun μ hμ => mem_ball_zero_iff.mpr ((norm_pull_le r fin μ).trans_lt (mem_ball_zero_iff.mp hμ))

theorem pull_analytic : AnalyticOnNhd ℂ (pull r fin) (Metric.ball 0 1) :=
  (pull r fin).analyticOnNhd _

end Surface.Beltrami
