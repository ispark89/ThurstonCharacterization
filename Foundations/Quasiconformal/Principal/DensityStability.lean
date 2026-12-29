/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.StrongMultiplier
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {R k : ℝ} {μ : Coeff}

theorem Supported.smul (h : Supported R μ) (t : ℂ) : Supported R (t • μ) := by
  filter_upwards [h,Lp.coeFn_smul t μ] with z b e hz
  rw [e,Pi.smul_apply,b hz,smul_zero]

theorem density_stable (T : PlaneLp p →L[ℂ] PlaneLp p) (pt : p ≠ ⊤)
    {ν : ℕ → Coeff} (bd : ∀ n, ‖ν n‖ ≤ k) (mk : ‖μ‖ ≤ k)
    (sn : ∀ n, Supported R (ν n)) (s : Supported R μ)
    (lim : ∀ᵐ z : ℂ, Tendsto (fun n => ν n z) atTop (𝓝 (μ z))) (con : k * ‖T‖ < 1) :
    Tendsto (fun n => localizedDensity T R (ν n)) atTop (𝓝 (localizedDensity T R μ)) := by
  let F := localizedDensity T R
  let A := multiplication p
  let b := diskIndicator p R
  have fix (v : Coeff) (h : ‖v‖ ≤ k) (hs : Supported R v) :
      F v = A v (T (F v) + b) := by
    unfold F localizedDensity
    rw [diskCoeff_eq_of_support R v hs,map_add]
    exact density_equation T v _ ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_lt con)
  let y := T (F μ) + b
  have l := strong_multiplier pt bd lim y
  have cp := sub_pos.mpr con
  rw [tendsto_iff_dist_tendsto_zero] at l ⊢
  have u : Tendsto (fun n => dist (A (ν n) y) (A μ y) / (1-k*‖T‖)) atTop (𝓝 0) := by
    simpa using! l.div_const (1-k*‖T‖)
  apply squeeze_zero (fun n => dist_nonneg) _ u
  intro n
  let v := ν n
  have d : F v - F μ = A v (T (F v - F μ)) + (A v y - A μ y) := by
    calc
      _ = A v (T (F v) + b) - A μ (T (F μ) + b) := congrArg₂ (· - ·) (fix v (bd n) (sn n)) (fix μ mk s)
      _ = _ := by unfold y; simp only [map_sub,map_add]; abel
  have est := (A v).le_opNorm (T (F v - F μ))
  have q : ‖A v (T (F v - F μ))‖ ≤ k * (‖T‖ * ‖F v - F μ‖) :=
    est.trans (mul_le_mul ((multiplication_norm p v).trans (bd n)) (T.le_opNorm _)
      (norm_nonneg _) ((norm_nonneg _).trans (bd n)))
  rw [le_div_iff₀ cp,dist_eq_norm,dist_eq_norm]
  change ‖F v - F μ‖ * _ ≤ ‖A v y - A μ y‖
  have a : ‖F v - F μ‖ ≤ k * (‖T‖ * ‖F v - F μ‖) + ‖A v y - A μ y‖ :=
    (congrArg norm d).le.trans ((norm_add_le _ _).trans (add_le_add_left q _))
  linarith

end Quasiconformal.AhlforsBers
end
