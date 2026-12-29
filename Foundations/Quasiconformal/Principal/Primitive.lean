/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.LogEquation
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

def differential (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • conjCLE.toContinuousLinearMap

theorem differential_apply (a b x : ℂ) :
    differential a b x = a*x + b*conj x := rfl

theorem differential_parts (a b : ℂ) :
    dz (differential a b) = a ∧ dbar (differential a b) = b := by
  simp only [dz,dbar,differential_apply,map_one,conj_I]
  constructor <;> ring_nf <;> rw [I_sq] <;> ring

theorem differential_inj (a b : ℂ) (lt : ‖b‖ < ‖a‖) :
    Injective (differential a b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  by_contra h
  have n := congrArg norm (eq_neg_of_add_eq_zero_left (show a*x + b*conj x = 0 from e))
  rw [norm_mul,norm_neg,norm_mul,norm_conj] at n
  exact (mul_lt_mul_of_pos_right lt (norm_pos_iff.mpr h)).ne n.symm

private theorem expandLinear (L : ℂ →L[ℝ] ℂ) (u : ℂ) :
    L u = u * dz L + conj u * dbar L := by
  have e : u = u.re • (1 : ℂ) + u.im • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    L u = L (u.re • (1 : ℂ) + u.im • I) := congrArg L e
    _ = _ := by
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
      apply Complex.ext <;> simp [dz, dbar] <;> ring

/-- Integrate the closed real-linear one-form exp(u) (dz + μ dbar z). -/
theorem integrate_log {μ u : ℂ → ℂ} (dm : ContDiff ℝ 1 μ) (du : ContDiff ℝ 1 u)
    (eq : ∀ z, dbar (fderiv ℝ u z) = μ z * dz (fderiv ℝ u z) + dz (fderiv ℝ μ z)) :
    ∃ F : ℂ → ℂ, ContDiff ℝ 1 F ∧
      ∀ z, fderiv ℝ F z = differential (exp (u z)) (exp (u z) * μ z) := by
  let a := fun z => exp (u z)
  let b := fun z => a z * μ z
  let W := fun z => differential (a z) (b z)
  have da : Differentiable ℝ a := (du.differentiable one_ne_zero).cexp
  have db : Differentiable ℝ b := da.mul (dm.differentiable one_ne_zero)
  have dw : Differentiable ℝ W := (da.smul_const _).add (db.smul_const _)
  have sym (z x y) : fderiv ℝ W z x y = fderiv ℝ W z y x := by
    have ea : fderiv ℝ a z = a z • fderiv ℝ u z :=
      ((du.differentiable one_ne_zero z).hasFDerivAt.cexp).fderiv
    have eb := ((da z).hasFDerivAt.mul (dm.differentiable one_ne_zero z).hasFDerivAt).fderiv
    have ew := (((da z).hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
      ((db z).hasFDerivAt.smul_const conjCLE.toContinuousLinearMap)).fderiv
    change fderiv ℝ W z = _ at ew
    change fderiv ℝ b z = _ at eb
    rw [ew,eb,ea]
    change a z * fderiv ℝ u z x * y + (a z * fderiv ℝ μ z x + μ z * (a z * fderiv ℝ u z x)) * conj y = a z * fderiv ℝ u z y * x + (a z * fderiv ℝ μ z y + μ z * (a z * fderiv ℝ u z y)) * conj x
    rw [expandLinear (fderiv ℝ u z) x,expandLinear (fderiv ℝ u z) y,
      expandLinear (fderiv ℝ μ z) x,expandLinear (fderiv ℝ μ z) y,eq z]
    ring
  obtain ⟨F,h⟩ := (convex_univ : Convex ℝ (univ : Set ℂ)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ dw.differentiableOn (fun z _ => sym z)
  have der : fderiv ℝ F = W := funext fun z => (h z trivial).fderiv
  exact ⟨F,contDiff_one_iff_fderiv.mpr ⟨fun z => (h z trivial).differentiableAt,der.symm ▸ dw.continuous⟩,
    congrFun der⟩

end Quasiconformal.AhlforsBers
end
