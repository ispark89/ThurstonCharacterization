/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SphereMRMT
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

open Surface

/-- Pull back along a periodic parameter. Clipping the representative at
the essential bound gives pointwise control even on the exceptional set. -/
theorem strip_coefficient {μ : Coeff} {f : ℂ ≃ₜ ℂ} (a : NormalPlane μ f)
    {p : ℂ → ℂ} (me : Measurable p) (per : ∀ z, p (z+1) = p z) :
    ∃ m : ℂ → ℂ, Measurable m ∧ (∀ z, ‖m z‖ ≤ ‖μ‖) ∧ (∀ z, m (z+1) = m z) ∧
      ∀ᵐ z : ℂ, AnalyticAt ℂ p z → deriv p z ≠ 0 →
        dbar (fderiv ℝ (f ∘ p) z) = m z * dz (fderiv ℝ (f ∘ p) z) := by
  let bounded := {z : ℂ | ‖μ z‖ ≤ ‖μ‖}
  let u := bounded.indicator ⇑μ
  let m := fun z => u (p z) * conj (deriv p z) / deriv p z
  have mb : Measurable u := (Lp.stronglyMeasurable μ).measurable.indicator
    (measurableSet_le (Lp.stronglyMeasurable μ).measurable.norm measurable_const)
  have md := _root_.measurable_deriv p
  refine ⟨m,((mb.comp me).mul (continuous_conj.measurable.comp md)).div md,?_,?_,?_⟩
  · intro z
    have b : ‖u (p z)‖ ≤ ‖μ‖ := by
      by_cases hz : p z ∈ bounded
      · unfold u; rw [indicator_of_mem hz]; exact hz
      · unfold u; rw [indicator_of_notMem hz,norm_zero]; exact norm_nonneg _
    unfold m
    rw [norm_div,norm_mul,norm_conj,mul_div_assoc]
    by_cases h : deriv p z = 0
    · simp [h]
    rw [div_self (norm_ne_zero_iff.mpr h),mul_one]
    exact b
  · intro z
    have dv := congrArg (fun g : ℂ → ℂ => deriv g z) (funext per)
    change deriv (fun x => p (x+1)) z = deriv p z at dv
    rw [deriv_comp_add_const] at dv
    simp only [m,per,dv]
  · have pull := ae_preimage_on_regular p (ae_iff.mp (a.2.2.2.and (ae_bound μ)))
    filter_upwards [pull] with z r an ne
    obtain ⟨h,b⟩ := not_not.mp (r ⟨_,an.hasStrictDerivAt,ne⟩)
    have d : HasFDerivAt p (Slope (deriv p z)) z :=
      an.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have e : u (p z) = μ (p z) := indicator_of_mem (show p z ∈ bounded from b) _
    unfold m
    rw [(h.1.hasFDerivAt.comp z d).fderiv,(slope_pre _ _).1,(slope_pre _ _).2,h.2,e]
    field_simp

end Quasiconformal.AhlforsBers
end
