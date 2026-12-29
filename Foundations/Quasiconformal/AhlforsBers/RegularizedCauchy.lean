/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.DerivativeDensity
public import Foundations.Quasiconformal.AhlforsBers.PrincipalValue
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
/-! # Smooth regularization of the Cauchy kernel

Cε(z) = conj z / (ε + |z|²). Its Wirtinger derivatives are
∂Cε = -Kε and ∂̄Cε = Aε, where Kε converges off zero to 1/z²
and Aε is the radial approximate identity of mass π. -/
open MeasureTheory Filter Set Topology Complex SchwartzMap
open scoped ENNReal FourierTransform LineDeriv ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Beltrami

def regDen (ε : ℝ) (z : ℂ) : ℝ := ε + ‖z‖^2

def cauchyReg (ε : ℝ) (z : ℂ) : ℂ := (regDen ε z)⁻¹ • conj z

def beurlingReg (ε : ℝ) (z : ℂ) : ℂ := ((regDen ε z)^2)⁻¹ • (conj z)^2

def massReg (ε : ℝ) (z : ℂ) : ℝ := ε/(regDen ε z)^2

theorem regDen_pos {ε : ℝ} (hε : 0 < ε) (z : ℂ) : 0 < regDen ε z := by
  unfold regDen
  positivity

theorem cauchyReg_fderiv {ε : ℝ} (hε : 0 < ε) (z v : ℂ) :
    fderiv ℝ (cauchyReg ε) z v =
      (regDen ε z)⁻¹ • conj v -
      ((2 * inner ℝ z v) / (regDen ε z)^2) • conj z := by
  let D := regDen ε z
  have hp : 0 < D := regDen_pos hε z
  have hd : HasFDerivAt (regDen ε) (2 • innerSL ℝ z) z := by
    unfold regDen
    exact (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add ε
  have hi := (hasFDerivAt_inv' hp.ne').comp z hd
  have hc := hi.smul (conjCLE.hasFDerivAt (x := z))
  rw [show fderiv ℝ (cauchyReg ε) z = _ from hc.fderiv]
  change (regDen ε z)⁻¹ • conj v + _ = _
  simp [ContinuousLinearMap.mulLeftRight_apply,div_eq_mul_inv]
  ring

theorem cauchyReg_differentiable {ε : ℝ} (hε : 0 < ε) :
    Differentiable ℝ (cauchyReg ε) := by
  intro z
  let D := regDen ε z
  have hp : 0 < D := regDen_pos hε z
  have hd : HasFDerivAt (regDen ε) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add ε
  exact (((hasFDerivAt_inv' hp.ne').comp z hd).smul
    (conjCLE.hasFDerivAt (x := z))).differentiableAt

/-- Wirtinger signs and constants of the smooth Cauchy regularization. -/
theorem cauchyReg_dz {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    dz (fderiv ℝ (cauchyReg ε) z) = -beurlingReg ε z := by
  rw [dz,cauchyReg_fderiv hε,cauchyReg_fderiv hε]
  unfold beurlingReg
  simp [Complex.inner, Complex.mul_re,Complex.real_smul]
  have hz : (↑z.re - ↑z.im * I : ℂ) = conj z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  ring_nf
  rw [I_sq]
  linear_combination -(↑(regDen ε z))⁻¹ ^ 2 * conj z * hz

theorem cauchyReg_dbar {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    dbar (fderiv ℝ (cauchyReg ε) z) = (massReg ε z : ℂ) := by
  rw [dbar,cauchyReg_fderiv hε,cauchyReg_fderiv hε]
  have hz : z * conj z = (‖z‖^2:ℝ) := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have d : (regDen ε z : ℂ) ≠ 0 := by exact_mod_cast (regDen_pos hε z).ne'
  unfold massReg
  simp [Complex.inner,Complex.mul_re,Complex.real_smul]
  field_simp
  have hz' : (↑z.re + ↑z.im * I : ℂ) * conj z = ↑‖z‖^2 := by
    rw [Complex.re_add_im]
    exact_mod_cast hz
  unfold regDen at *
  push_cast at *
  linear_combination (norm := ring_nf) -2 * hz'
  rw [I_sq]
  ring

end Quasiconformal.AhlforsBers
end
