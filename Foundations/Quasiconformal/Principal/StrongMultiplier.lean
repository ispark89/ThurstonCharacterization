/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SmoothApprox
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem strong_multiplier (pt : p ≠ ⊤) {ν : ℕ → Coeff} {μ : Coeff} {k : ℝ}
    (bd : ∀ n, ‖ν n‖ ≤ k) (lim : ∀ᵐ z : ℂ, Tendsto (fun n => ν n z) atTop (𝓝 (μ z)))
    (f : PlaneLp p) :
    Tendsto (fun n => multiplication p (ν n) f) atTop (𝓝 (multiplication p μ f)) := by
  let g (n) := multiplication p (ν n) f - multiplication p μ f
  have eq (n) : ∀ᵐ z : ℂ, g n z = (ν n z - μ z) * f z := by
    filter_upwards [Lp.coeFn_sub (multiplication p (ν n) f) (multiplication p μ f),
      multiplication_ae p (ν n) f,multiplication_ae p μ f] with z a b c
    exact a.trans (by simp only [Pi.sub_apply,b,c,sub_mul])
  have pn : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have pp := ENNReal.toReal_pos pn pt
  let B := fun z : ℂ => ((k + ‖μ‖)*‖f z‖)^p.toReal
  have bi : Integrable B volume := by
    have kn := (norm_nonneg _).trans (bd 0)
    simp only [B,Real.mul_rpow (show 0 ≤ k+‖μ‖ by positivity) (norm_nonneg _)]
    exact ((Lp.memLp f).integrable_norm_rpow pn pt).const_mul _
  have t : Tendsto (fun n => ∫ z : ℂ, ‖g n z‖ ^ p.toReal) atTop (𝓝 (∫ _ : ℂ, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence B
      (fun n => ((Lp.memLp (g n)).integrable_norm_rpow pn pt).aestronglyMeasurable) bi
    · intro n
      filter_upwards [eq n,ae_bound (ν n),ae_bound μ] with z e h a
      rw [e,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_mul]
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add (h.trans (bd n)) a)) (norm_nonneg _)) pp.le
    filter_upwards [ae_all_iff.mpr eq,lim] with z e h
    have l : Tendsto (fun n => g n z) atTop (𝓝 0) := by
      simp only [e]
      simpa using! (h.sub (tendsto_const_nhds (x:=μ z))).mul (tendsto_const_nhds (x:=f z))
    simpa [Real.zero_rpow pp.ne'] using! l.norm.rpow_const (Or.inr pp.le)
  rw [integral_zero] at t
  have l := t.rpow_const (p := p.toReal⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity : p.toReal⁻¹ ≠ 0)] at l
  rw [tendsto_iff_dist_tendsto_zero]
  apply l.congr'
  filter_upwards with n
  rw [dist_eq_norm]
  exact (lpNorm_eq_integral_norm_rpow_toReal pn pt (Lp.memLp (g n)).aestronglyMeasurable).symm

end Quasiconformal.AhlforsBers
end
