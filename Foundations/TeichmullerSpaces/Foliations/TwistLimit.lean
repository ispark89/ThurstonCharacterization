/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FlatPresentation

@[expose] public section
open Surface Surface.FiniteType
/-! # Weighted multicurves as limits of weighted single curves

Assume a transverse curve and the same-sign multitwist estimate.
Round each twist count up with a strict increment, even when the
weight vanishes. The common scaling removes the rounding errors
as well as the bounded intersection error for each test curve. -/
open Filter Topology
namespace Teichmuller.Foliations

theorem multitwist_approx {C : Type} (i : C → C → ℝ) {n : ℕ}
    (a : Fin n → C) (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (b : C)
    (cross : ∀ j, 0 < i (a j) b)
    (tw : (Fin n → ℕ) → C)
    (est : ∀ (e : Fin n → ℕ), (∀ j, 0 < e j) → ∀ d,
      |i (tw e) d - ∑ j, (e j : ℝ) * i (a j) b * i (a j) d| ≤ i b d) :
    ∃ (γ : ℕ → C) (r : ℕ → ℝ), (∀ m, 0 < r m) ∧
      Tendsto (fun m d => r m * i (γ m) d) atTop (𝓝 (fun d => ∑ j, w j * i (a j) d)) := by
  let r (m : ℕ) : ℝ := 1 / (m + 1 : ℝ)
  let x (j : Fin n) := w j / i (a j) b
  let e (m : ℕ) (j : Fin n) := ⌊(m + 1 : ℝ) * x j⌋₊ + 1
  have rp (m) : 0 < r m := by unfold r; positivity
  have rt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have round (j) : Tendsto (fun m => r m * (e m j : ℝ)) atTop (𝓝 (x j)) := by
    have t : Tendsto (fun m => x j + r m) atTop (𝓝 (x j)) := by
      simpa using rt.const_add (x j)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    · intro m
      simp only [r,e,Nat.cast_add,Nat.cast_one,one_div]
      rw [le_inv_mul_iff₀ (by positivity)]
      exact (Nat.lt_floor_add_one _).le
    · intro m
      have u := Nat.floor_le (show 0 ≤ (m + 1 : ℝ) * x j from
        mul_nonneg (by positivity) (div_nonneg (hw j) (cross j).le))
      simp only [r,e,Nat.cast_add,Nat.cast_one,one_div]
      rw [inv_mul_le_iff₀ (by positivity), mul_add, mul_inv_cancel₀ (by positivity)]
      exact add_le_add_left u _
  refine ⟨fun m => tw (e m),r,rp,tendsto_pi_nhds.mpr fun d => ?_⟩
  let s (m : ℕ) := ∑ j, (e m j : ℝ) * i (a j) b * i (a j) d
  have st : Tendsto (fun m => r m * s m) atTop (𝓝 (∑ j, w j * i (a j) d)) := by
    simp only [s,Finset.mul_sum,← mul_assoc]
    apply tendsto_finsetSum
    intro j _
    simpa only [x,div_mul_cancel₀ _ (cross j).ne'] using
      ((round j).mul_const (i (a j) b)).mul_const (i (a j) d)
  have err : Tendsto (fun m => r m * (i (tw (e m)) d - s m)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_
      (show Tendsto (fun m => r m * i b d) atTop (𝓝 0) by simpa using rt.mul_const (i b d))
    intro m
    rw [norm_mul,Real.norm_of_nonneg (rp m).le,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (est (e m) (fun _ => Nat.succ_pos _) d) (rp m).le
  simpa only [mul_sub,sub_add_cancel,zero_add] using err.add st

end Teichmuller.Foliations
