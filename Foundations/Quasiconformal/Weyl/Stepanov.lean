/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # Pointwise upper Lipschitz bounds and differentiability

Partition the points with finite upper metric derivative into countably
many sets with uniform bounds and radii. At almost every point of each
set, Rademacher gives a derivative within the set. Off-center Lebesgue
density allows a perturbation of each nearby point into the set, at
arbitrarily small relative cost. No measurability of the original map
or of its level sets is required.
-/

open Filter Topology Set Metric MeasureTheory Asymptotics
open scoped NNReal
noncomputable section
namespace Surface.Weyl


/-- A non-centered ball of any fixed positive relative radius meets s,
eventually as its center tends to almost any point of s. -/
private theorem ae_close_fixed (s : Set ℂ) (c : ℝ) (hc : 0 < c) :
    ∀ᵐ x : ℂ, x ∈ s → ∀ᶠ y in 𝓝 x, ∃ z ∈ s, dist z y ≤ c * dist y x := by
  filter_upwards [ae_imp_of_ae_restrict
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{0,0} volume s c⁻¹)] with x h xs
  let δ (y : ℂ) := c * dist y x
  have t : Tendsto δ (𝓝[≠] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have cont : Continuous δ := continuous_const.mul (continuous_id.dist continuous_const)
      simpa [δ] using cont.continuousWithinAt (s := {x}ᶜ) (x := x) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_pos hc (dist_pos.mpr hy)
  have mem (y : ℂ) : x ∈ closedBall y (c⁻¹ * δ y) := by
    rw [mem_closedBall, dist_comm]
    exact (inv_mul_cancel_left₀ hc.ne' (dist y x)).symm.le
  have tend := h xs id δ t (Eventually.of_forall mem)
  have ev := eventually_nhdsWithin_iff.mp (tend.eventually_ne one_ne_zero)
  filter_upwards [ev] with y hy
  by_cases e : y = x
  · exact ⟨x,xs,by simp [e]⟩
  have ne : volume (s ∩ closedBall y (δ y)) ≠ 0 := by
    intro null
    exact hy e (by simp only [id_eq, null, ENNReal.zero_div])
  obtain ⟨z,hz,hzy⟩ := nonempty_of_measure_ne_zero ne
  exact ⟨z,hz,mem_closedBall.mp hzy⟩

private theorem ae_close (s : Set ℂ) :
    ∀ᵐ x : ℂ, x ∈ s → ∀ c : ℝ, 0 < c → ∀ᶠ y in 𝓝 x, ∃ z ∈ s, dist z y ≤ c * dist y x := by
  have ae : ∀ᵐ x : ℂ, ∀ n : ℕ, x ∈ s →
      ∀ᶠ y in 𝓝 x, ∃ z ∈ s, dist z y ≤ (1 / ((n:ℝ) + 1)) * dist y x :=
    ae_all_iff.mpr (fun n => ae_close_fixed s _ (by positivity))
  filter_upwards [ae] with x h xs c hc
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hc
  filter_upwards [h n xs] with y hy
  obtain ⟨z,hz,le⟩ := hy
  exact ⟨z,hz,le.trans (mul_le_mul_of_nonneg_right hn.le dist_nonneg)⟩

private def level (f : ℂ → ℂ) (C : ℝ) : Set ℂ :=
  {x | ‖f x‖ ≤ C ∧ ∀ y, dist y x < C⁻¹ → dist (f y) (f x) ≤ C * dist y x}

private theorem lip_level (f : ℂ → ℂ) {C : ℝ} (hc : 1 ≤ C) :
    LipschitzOnWith ⟨2*C*C, by nlinarith [sq_nonneg C]⟩ f (level f C) := by
  have hp : 0 < C := zero_lt_one.trans_le hc
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change dist (f x) (f y) ≤ 2*C*C * dist x y
  by_cases h : dist x y < C⁻¹
  · exact (hy.2 x h).trans (mul_le_mul_of_nonneg_right (by nlinarith) dist_nonneg)
  · calc
      dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * C := by linarith [hx.1,hy.1]
      _ = 2 * C * C * C⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity)

private theorem extend_derivative {f : ℂ → ℂ} {x : ℂ} {C : ℝ} (hc : 0 < C)
    (approx : ∀ c : ℝ, 0 < c →
      ∀ᶠ y in 𝓝 x, ∃ z ∈ level f C, dist z y ≤ c * dist y x)
    {L : ℂ →L[ℝ] ℂ} (d : HasFDerivWithinAt f L (level f C) x) :
    HasFDerivAt f L x := by
  apply hasFDerivAt_iff_isLittleO.mpr
  refine isLittleO_iff.mpr fun ε he => ?_
  let c := min 1 (ε / 2 / (C + ‖L‖))
  have pc : 0 < c := lt_min zero_lt_one (by positivity)
  have sc : (C + ‖L‖) * c ≤ ε / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (show 0 < C + ‖L‖ by positivity)).mp (min_le_right _ _)
  have hd := eventually_nhdsWithin_iff.mp
    ((hasFDerivWithinAt_iff_isLittleO.mp d).bound (show 0 < ε/4 by positivity))
  obtain ⟨r,pr,lower⟩ := Metric.eventually_nhds_iff.mp hd
  filter_upwards [approx c pc,ball_mem_nhds x (show 0 < r/2 by positivity),
    ball_mem_nhds x (inv_pos.mpr hc)] with y hy ny dy
  obtain ⟨z,hz,hzy⟩ := hy
  have near : dist z y ≤ dist y x :=
    hzy.trans (mul_le_of_le_one_left dist_nonneg (min_le_left _ _))
  have twice : dist z x ≤ 2 * dist y x := by linarith [dist_triangle z y x]
  have smaller : dist z x < r := twice.trans_lt (by linarith [mem_ball.mp ny])
  have fst := lower smaller hz
  have sec : ‖f y - f z‖ ≤ C * dist z y := by
    rw [← dist_eq_norm,dist_comm z y]
    exact hz.2 y (by rw [dist_comm]; exact near.trans_lt (mem_ball.mp dy))
  have trd : ‖L (y-z)‖ ≤ ‖L‖ * dist z y := by
    rw [dist_comm,dist_eq_norm]
    exact L.le_opNorm _
  have small : (C + ‖L‖) * dist z y ≤ ε / 2 * dist y x := by
    refine (mul_le_mul_of_nonneg_left hzy (show 0 ≤ C + ‖L‖ by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right sc dist_nonneg
  rw [← dist_eq_norm z x] at fst
  rw [← dist_eq_norm y x]
  calc
    ‖f y - f x - L (y-x)‖ =
      ‖(f z - f x - L (z-x)) + ((f y - f z) - L (y-z))‖ := by
        rw [map_sub,map_sub,map_sub]
        congr 1
        abel
    _ ≤ ε/4 * dist z x + (C * dist z y + ‖L‖ * dist z y) :=
      norm_add_le_of_le fst ((norm_sub_le _ _).trans (add_le_add sec trd))
    _ ≤ ε * dist y x := by linarith [mul_le_mul_of_nonneg_left twice he.le]

private theorem ae_level (f : ℂ → ℂ) {C : ℝ} (hc : 1 ≤ C) :
    ∀ᵐ x : ℂ, x ∈ level f C → DifferentiableAt ℝ f x := by
  filter_upwards [ae_close (level f C),
    (lip_level f hc).ae_differentiableWithinAt_of_mem (μ := volume)] with x close d hx
  obtain ⟨L,hL⟩ := d hx
  exact (extend_derivative (zero_lt_one.trans_le hc) (close hx) hL).differentiableAt

/-- Stepanov's differentiability theorem on the complex plane. Pointwise
Lipschitz control on some neighborhood suffices almost everywhere. -/
theorem stepanov (f : ℂ → ℂ) :
    ∀ᵐ x : ℂ, (∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ C * dist y x) →
      DifferentiableAt ℝ f x := by
  have ae : ∀ᵐ x : ℂ, ∀ n : ℕ, x ∈ level f ((n:ℝ)+1) → DifferentiableAt ℝ f x :=
    ae_all_iff.mpr (fun n => ae_level f (by simp))
  filter_upwards [ae] with x h hx
  obtain ⟨C,_,bound⟩ := hx
  obtain ⟨r,pr,hr⟩ := Metric.eventually_nhds_iff.mp bound
  obtain ⟨n,hn⟩ := exists_nat_gt (max C (max ‖f x‖ r⁻¹))
  obtain ⟨c,hf,hR⟩ := (and_congr_right fun _ => max_lt_iff).mp (max_lt_iff.mp hn)
  apply h n
  refine ⟨by linarith,fun y hy => ?_⟩
  have inv : ((n:ℝ)+1)⁻¹ < r := inv_lt_of_inv_lt₀ pr (by linarith)
  exact (hr (hy.trans inv)).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

end Surface.Weyl
end
