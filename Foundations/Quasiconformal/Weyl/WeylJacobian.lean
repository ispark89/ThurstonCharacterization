/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.Wirtinger
public import Foundations.Quasiconformal.Weyl.WeylTest
public import Foundations.Quasiconformal.Weyl.Admissible

@[expose] public section
/-! # Jacobian cancellation for two solutions -/
open Complex Set Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Surface.Weyl
open Beltrami

def jac (L : ℂ →L[ℝ] ℂ) : ℝ := (conj (L 1) * L I).im

theorem jac_eq (L : ℂ →L[ℝ] ℂ) : jac L = ‖dz L‖ ^ 2 - ‖dbar L‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp [jac, dz, dbar, normSq_apply]
  ring

private theorem decompose (L : ℂ →L[ℝ] ℂ) (u : ℂ) :
    L u = u.re * L 1 + u.im * L I := by
  have e : u = u.re • (1 : ℂ) + u.im • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    L u = L (u.re • (1 : ℂ) + u.im • I) := congrArg L e
    _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

theorem jac_control {μ : ℂ} {L : ℂ →L[ℝ] ℂ} (small : ‖μ‖ < 1)
    (eq : dbar L = μ * dz L) :
    0 ≤ jac L ∧ (jac L = 0 → L = 0) := by
  have ep : 0 < 1 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
  have val : jac L = (1 - ‖μ‖ ^ 2) * ‖dz L‖ ^ 2 := by
    rw [jac_eq,eq,norm_mul]
    ring
  refine ⟨val.symm ▸ mul_nonneg ep.le (sq_nonneg _),fun h => ?_⟩
  have a : dz L = 0 := norm_eq_zero.mp (by
    have := (mul_eq_zero.mp (val.symm.trans h)).resolve_left ep.ne'
    nlinarith)
  have b : dbar L = 0 := by rw [eq,a,mul_zero]
  unfold dz at a
  unfold dbar at b
  have c : L 1 = 0 := by linear_combination a + b
  have d : L I = 0 := by
    apply (mul_eq_zero.mp (show I * L I = 0 by linear_combination b - a)).resolve_left I_ne_zero
  ext1 z
  simp [decompose L z,c,d]

def wedge (L M : ℂ →L[ℝ] ℂ) : ℂ := L 1 * M I - L I * M 1

theorem wedge_eq_zero {μ : ℂ} {L M : ℂ →L[ℝ] ℂ}
    (l : dbar L = μ * dz L) (m : dbar M = μ * dz M) :
    wedge L M = 0 := by
  have aux : I * wedge L M = 2 * (dz L * dbar M - dbar L * dz M) := by
    unfold wedge dz dbar
    ring
  rw [m,l] at aux
  apply (mul_eq_zero.mp (aux.trans (by ring))).resolve_left I_ne_zero

theorem wedge_chain (L M : ℂ →L[ℝ] ℂ) :
    I * wedge L (M.comp L) = (M 1 + I * M I) * jac L := by
  simp only [wedge, ContinuousLinearMap.comp_apply, decompose M (L 1), decompose M (L I)]
  apply Complex.ext <;> simp [jac] <;> ring

theorem wedge_test {g φ : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hp : DifferentiableAt ℝ φ (g z)) :
    I * wedge (fderiv ℝ g z) (fderiv ℝ (φ ∘ g) z) =
      barD φ (g z) * jac (fderiv ℝ g z) := by
  rw [fderiv_comp z hp hg]
  exact wedge_chain _ _

theorem wedge_product {f g φ : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hp : DifferentiableAt ℝ φ (g z))
    (hz : wedge (fderiv ℝ g z) (fderiv ℝ f z) = 0) :
    I * wedge (fderiv ℝ g z) (fderiv ℝ (fun x => f x * (φ ∘ g) x) z) =
      f z * barD φ (g z) * jac (fderiv ℝ g z) := by
  have e := wedge_test hg hp
  rw [mul_assoc,← e]
  have hv := hp.comp z hg
  rw [show (fun x => f x * (φ ∘ g) x) = f * (φ ∘ g) from rfl, fderiv_mul hf hv]
  simp [wedge,smul_eq_mul] at hz ⊢
  linear_combination I * φ (g z) * hz

end Surface.Weyl
end
