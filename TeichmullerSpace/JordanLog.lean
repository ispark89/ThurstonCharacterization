/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Orientation
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! # A logarithm obstruction for a circle embedded in the plane

A map sufficiently close to the inverse parametrization cannot avoid zero
throughout a disk containing the curve. No smoothness of the curve is used.
-/
open Topology Filter Set
namespace Thurston.Jordan

theorem no_log_on_circle (L : Circle → ℂ) (hc : Continuous L)
    (he : ∀ z : Circle, Complex.exp (L z) = (z : ℂ)) : False := by
  let u : ℝ → ℂ := L ∘ Circle.exp
  let v : ℝ → ℂ := fun t => (t : ℂ) * Complex.I + L 1
  have eq : u = v := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (hc.comp Circle.exp.continuous)
      (by unfold v; fun_prop) ?_ 0 ?_
    · funext t
      apply Subtype.ext
      change Complex.exp (L (Circle.exp t)) = Complex.exp ((t : ℂ) * Complex.I + L 1)
      rw [he, Circle.coe_exp, Complex.exp_add, he, Circle.coe_one, mul_one]
    · simp [u, v]
  have per : Circle.exp (2 * Real.pi) = 1 := by
    apply Subtype.ext
    rw [Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
      Circle.coe_one]
  have e := congrFun eq (2 * Real.pi)
  have nz : ((↑(2 * Real.pi : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
      Complex.I_ne_zero
  simp only [u, Function.comp_apply, per, v] at e
  exact nz (add_right_cancel (e.symm.trans (zero_add _).symm))

private theorem in_slit {z w : ℂ} (hw : ‖w‖ = 1) (h : ‖z - w‖ < 1) :
    z / w ∈ Complex.slitPlane := by
  have ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have lt : ‖z / w - 1‖ < 1 := by
    rw [div_sub_one ne, norm_div, hw, div_one]
    exact h
  have t := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt lt)).1
  rw [Complex.sub_re, Complex.one_re] at t
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))

/-- Lift the radial homotopy through the exponential map. -/
theorem disk_log {C : Set ℂ} {r : ℝ} (hr : 0 ≤ r) (bound : ∀ x ∈ C, ‖x‖ ≤ r)
    {g : ℂ → ℂ} (hg : Continuous g) (nz : ∀ z : ℂ, ‖z‖ ≤ r → g z ≠ 0) :
    ∃ L : C → ℂ, Continuous L ∧ ∀ z : C, Complex.exp (L z) = g z := by
  let u : unitInterval × ↥C → ℂ := fun p => (p.1.val : ℂ) * p.2.val
  have hu (p : unitInterval × ↥C) : ‖u p‖ ≤ r := by
    rw [show u p = _ * _ from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg p.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans (bound _ p.2.property)
  let H : ContinuousMap (unitInterval × ↥C) {z : ℂ // z ≠ 0} :=
    ⟨fun p => ⟨g (u p), nz _ (hu p)⟩, (hg.comp (show Continuous u by unfold u; fun_prop)).subtype_mk _⟩
  let i : ContinuousMap ↥C ℂ := .const _ (Complex.log (g 0))
  have start : ∀ y, H (0, y) = (⟨Complex.exp (i y), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    intro y
    apply Subtype.ext
    change g ((↑(0 : ℝ) : ℂ) * y.val) = Complex.exp (Complex.log (g 0))
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_log (nz 0 (by simpa using hr))]
  let A := Complex.isCoveringMap_exp.liftHomotopy H i start
  refine ⟨fun y => A (1, y), A.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
  intro y
  have e : Complex.exp (A (1, y)) = g ((↑(1 : ℝ) : ℂ) * y.val) :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H i start) (1, y))
  rwa [Complex.ofReal_one, one_mul] at e

theorem disk_zero {C : Set ℂ} (a : C ≃ₜ Circle) {r : ℝ}
    (hr : 0 ≤ r) (bound : ∀ x ∈ C, ‖x‖ ≤ r)
    {g : ℂ → ℂ} (hg : Continuous g) (near : ∀ x : C, ‖g x - (a x : ℂ)‖ < 1) :
    ∃ z : ℂ, ‖z‖ ≤ r ∧ g z = 0 := by
  by_contra! nz
  obtain ⟨L, hc, he⟩ := disk_log hr bound hg nz
  let q : C → ℂ := fun x => g x / (a x : ℂ)
  have cq : Continuous q :=
    (hg.comp continuous_subtypeVal).div (continuous_subtypeVal.comp a.continuous)
      (fun x => Circle.coe_ne_zero _)
  have sq (x : C) : q x ∈ Complex.slitPlane := in_slit (Circle.norm_coe _) (near x)
  let B : C → ℂ := fun x => L x - Complex.log (q x)
  have cb : Continuous B := hc.sub (cq.clog sq)
  apply no_log_on_circle (B ∘ a.symm) (cb.comp a.symm.continuous)
  intro z
  obtain ⟨x, rfl⟩ := a.surjective z
  rw [Function.comp_apply, a.symm_apply_apply]
  change Complex.exp (L x - Complex.log (q x)) = _
  rw [Complex.exp_sub, he, Complex.exp_log (Complex.slitPlane_ne_zero (sq x))]
  have hn : g x ≠ 0 := nz _ (bound _ x.property)
  exact div_div_cancel₀ hn

end Thurston.Jordan
