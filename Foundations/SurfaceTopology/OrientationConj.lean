/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Orientation
@[expose] public section
open Thurston Set Filter Topology Metric Complex
open scoped ComplexConjugate
noncomputable section
namespace Surface.Orientation

/-- Complex conjugation reverses the turn around each point. -/
theorem no_conj_orientation (x : ℂ) : ¬ SameOrientation x id conj := by
  rintro ⟨L, hL⟩
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hL)
  let u : ℝ → ℂ := fun t => (↑(Real.log (ε/2)) : ℂ) + t * period
  let p := fun t => x + Complex.exp (u t)
  have cu : Continuous u := by unfold u; fun_prop
  have cp : Continuous p := continuous_const.add (continuous_exp.comp cu)
  have prop (t : ℝ) : ContinuousAt L (p t) ∧
      conj (p t) - conj x = (p t - x) * Complex.exp (L (p t)) := by
    apply H
    · rw [dist_eq_norm, show p t - x = Complex.exp (u t) by simp [p], Complex.norm_exp]
      have re : (u t).re = Real.log (ε/2) := by simp [u, period]
      rw [re, Real.exp_log (half_pos hε)]
      exact half_lt_self hε
    · change p t ≠ x
      simp [p, Complex.exp_ne_zero]
  have identity (t : ℝ) : Complex.exp (u t + L (p t)) = Complex.exp (conj (u t)) := by
    rw [Complex.exp_add, Complex.exp_conj]
    simpa [p] using (prop t).2.symm
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp (identity 0)
  have cL : Continuous (L ∘ p) :=
    continuous_iff_continuousAt.mpr fun t => (prop t).1.comp cp.continuousAt
  have e : (fun t => u t + L (p t)) = fun t => conj (u t) + j * period := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (cu.add cL)
      ((continuous_conj.comp cu).add continuous_const) ?_ (0:ℝ) hj
    funext t
    exact Subtype.ext ((identity _).trans (exp_shift _ _).symm)
  have hu : u 1 = u 0 + period := by simp [u]
  have hp : p 1 = p 0 := by unfold p; rw [hu, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : conj (2:ℂ) = 2 := by simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal 2
  have rev : conj period = -period := by simp [period,h2]
  have h1 : u 1 + L (p 1) = conj (u 1) + j * period := congrFun e 1
  have h0 : u 0 + L (p 0) = conj (u 0) + j * period := congrFun e 0
  rw [hp, hu, map_add, rev] at h1
  have hper : period ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply hper
  linear_combination h1 / 2 - h0 / 2

end Surface.Orientation
end
