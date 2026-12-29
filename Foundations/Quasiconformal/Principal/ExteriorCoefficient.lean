/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.CompositionLimit
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

def outerChart (f : ℂ ≃ₜ ℂ) (z : ℂ) := (f z)⁻¹
def outerBack (f : ℂ ≃ₜ ℂ) (w : ℂ) := f.symm w⁻¹

@[simp] theorem outer_left (f : ℂ ≃ₜ ℂ) (z) : outerBack f (outerChart f z) = z := by
  simp [outerBack,outerChart]
@[simp] theorem outer_right (f : ℂ ≃ₜ ℂ) (w) : outerChart f (outerBack f w) = w := by
  simp [outerBack,outerChart]

/-- The residual coefficient in the reciprocal coordinate. Truncating the
representative on the exceptional null set makes the bound pointwise. -/
theorem exterior_coefficient (μ : Coeff) (f : ℂ ≃ₜ ℂ) (fz : f 0 = 0) :
    ∃ (ν : Coeff) (R : ℝ), 0 < R ∧ Supported R ν ∧ ‖ν‖ ≤ ‖μ‖ ∧
      ∀ᵐ w : ℂ, (‖outerBack f w‖ < 1 → ν w = 0) ∧
        (1 < ‖outerBack f w‖ → ‖μ (outerBack f w)‖ ≤ ‖μ‖ →
          ν w = μ (outerBack f w) * deriv (outerChart f) (outerBack f w) /
            conj (deriv (outerChart f) (outerBack f w))) := by
  let u := outerBack f
  let d := deriv (outerChart f) ∘ u
  let U := {w | 1 < ‖u w‖ ∧ ‖μ (u w)‖ ≤ ‖μ‖}
  let m := U.indicator (fun w => μ (u w) * d w / conj (d w))
  have mu : Measurable u := f.symm.continuous.measurable.comp measurable_inv
  have md : Measurable d := (_root_.measurable_deriv (outerChart f)).comp mu
  have mm := (Lp.stronglyMeasurable μ).measurable.comp mu
  have ms : MeasurableSet U := (measurableSet_lt measurable_const mu.norm).inter
    (measurableSet_le mm.norm measurable_const)
  have me : Measurable m := ((mm.mul md).div (continuous_conj.measurable.comp md)).indicator ms
  have b (w) : ‖m w‖ ≤ ‖μ‖ := by
    by_cases h : w ∈ U
    · unfold m
      rw [indicator_of_mem h,norm_div,norm_mul,norm_conj,mul_div_assoc]
      by_cases a : d w = 0
      · simp [a]
      rw [div_self (norm_ne_zero_iff.mpr a),mul_one]
      exact h.2
    rw [show m w = 0 from indicator_of_notMem h _,norm_zero]; exact norm_nonneg _
  have mem := memLp_top_of_bound (μ := volume) me.aestronglyMeasurable ‖μ‖ (ae_of_all volume b)
  let ν : Coeff := mem.toLp m
  have eq : ⇑ν =ᵐ[volume] m := mem.coeFn_toLp
  have ut : Tendsto u (cobounded ℂ) (𝓝 0) := by
    have h := (f.symm.continuous.tendsto 0).comp (tendsto_inv₀_cobounded (α := ℂ))
    rw [show f.symm 0 = 0 from f.symm_apply_eq.mpr fz.symm] at h
    exact h
  obtain ⟨A,_,ha⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (ut.eventually (ball_mem_nhds _ zero_lt_one))
  refine ⟨ν,max 1 A,zero_lt_one.trans_le (le_max_left _ _),?_,?_,?_⟩
  · filter_upwards [eq] with w h out
    have le := (le_max_right 1 A).trans (not_lt.mp (mt mem_ball_zero_iff.mpr out))
    have l : ‖u w‖ < 1 := mem_ball_zero_iff.mp (ha le)
    exact h.trans (indicator_of_notMem (fun a : w ∈ U => l.not_gt a.1) _)
  · apply Lp.norm_le_of_ae_bound_top (norm_nonneg _)
    filter_upwards [eq] with w h
    rw [h]; exact b w
  filter_upwards [eq] with w h
  rw [h]
  exact ⟨fun l => indicator_of_notMem (fun a : w ∈ U => l.not_gt a.1) _,
    fun l a => indicator_of_mem (show w ∈ U from ⟨l,a⟩) _⟩

theorem outer_analytic {f : ℂ ≃ₜ ℂ} {μ : Coeff} (fz : f 0 = 0)
    (ad : Admissible univ f) (eq : PlaneEquation (diskCoeff 1 μ) f)
    {z : ℂ} (hz : 1 < ‖z‖) : AnalyticAt ℂ (outerChart f) z := by
  have o : IsOpen {x : ℂ | 1 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have h := hol_off ad o (by
    filter_upwards [eq,diskForcing_ae ⊤ 1 μ] with x e a hx
    have zero : diskCoeff 1 μ x = 0 := a.trans
      (indicator_of_notMem (mt mem_ball_zero_iff.mp (not_lt_of_ge (le_of_lt hx))) _)
    rw [e.2,zero,zero_mul])
  have nz : f z ≠ 0 := fun a => (norm_pos_iff.mp (zero_lt_one.trans hz)) (f.injective (a.trans fz.symm))
  exact (h.analyticAt (o.mem_nhds hz)).inv nz

end Quasiconformal.AhlforsBers
end
