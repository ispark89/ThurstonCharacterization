/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SmoothPrincipal
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

theorem exact_norm (L : ℂ →L[ℝ] ℂ) (m : ℂ) (e : dbar L = m * dz L) :
    ‖L‖ = (1 + ‖m‖) * ‖dz L‖ := by
  have act (x : ℂ) : L x = (x + m * conj x) * dz L := by
    have ex : x = x.re • (1 : ℂ) + x.im • I := by
      rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
    calc
      L x = L (x.re • (1 : ℂ) + x.im • I) := congrArg L ex
      _ = x * dz L + conj x * dbar L := by
        rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
        apply Complex.ext <;> simp [dz,dbar] <;> ring
      _ = _ := by rw [e]; ring
  apply le_antisymm
  · apply L.opNorm_le_bound (by positivity)
    intro x
    rw [act,norm_mul]
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg (dz L))).trans
    rw [norm_mul,norm_conj]
    exact le_of_eq (by ring)
  obtain ⟨x,hx⟩ : ∃ x : ℂ, x ≠ 0 ∧ m * conj x = (‖m‖ : ℂ) * x := by
    by_cases h : m = 0
    · exact ⟨1,one_ne_zero,by simp [h]⟩
    obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq m zero_lt_two
    refine ⟨x,fun a => h (by simp [a]),?_⟩
    rw [norm_pow,← normSq_eq_norm_sq,← mul_conj]
    ring
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx.1)
  have a := L.le_opNorm x
  rw [act,hx.2,← one_add_mul,← Complex.ofReal_one,← Complex.ofReal_add,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at a
  exact (le_of_eq (by ring : (1+‖m‖)*‖dz L‖*‖x‖ = (1+‖m‖)*‖x‖*‖dz L‖)).trans a

theorem distortion_iff (L : ℂ →L[ℝ] ℂ) (m : ℂ) (e : dbar L = m * dz L)
    (nz : dz L ≠ 0) (lt : ‖m‖ < 1) (K : ℝ) :
    0 < jac L ∧ (‖L‖^2 ≤ K * jac L ↔ (1+‖m‖)/(1-‖m‖) ≤ K) := by
  have p := norm_pos_iff.mpr nz
  have q : 0 < 1 - ‖m‖ := sub_pos.mpr lt
  have j : jac L = (1 - ‖m‖) * ((1+‖m‖)*‖dz L‖^2) := by
    rw [jac_eq,e,norm_mul]; ring
  rw [j,exact_norm L m e]
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ q,← mul_assoc K,show ((1+‖m‖)*‖dz L‖)^2 =
    (1+‖m‖)*((1+‖m‖)*‖dz L‖^2) by ring]
  exact mul_le_mul_iff_left₀ (by positivity)
end Quasiconformal.AhlforsBers
end
