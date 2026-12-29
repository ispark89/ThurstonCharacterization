/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.BeurlingL2
public import Foundations.Quasiconformal.Beltrami.Wirtinger

@[expose] public section
/-! # Identifying the Beurling multiplier on smooth rapidly decreasing maps -/
open MeasureTheory Filter Topology SchwartzMap Complex
open scoped ENNReal ComplexConjugate FourierTransform LineDeriv
noncomputable section
namespace Quasiconformal.AhlforsBers

def schwartzDz (f : 𝓢(ℂ,ℂ)) : 𝓢(ℂ,ℂ) :=
  (1/2:ℂ) • (∂_{(1:ℂ)} f - I • ∂_{I} f)

def schwartzDbar (f : 𝓢(ℂ,ℂ)) : 𝓢(ℂ,ℂ) :=
  (1/2:ℂ) • (∂_{(1:ℂ)} f + I • ∂_{I} f)

theorem schwartzDz_apply (f : 𝓢(ℂ,ℂ)) (z : ℂ) :
    schwartzDz f z = Surface.Beltrami.dz (fderiv ℝ (f : ℂ → ℂ) z) := by
  simp only [schwartzDz,smul_apply,sub_apply,SchwartzMap.lineDerivOp_apply,
    f.differentiable.differentiableAt.lineDeriv_eq_fderiv,smul_eq_mul,Surface.Beltrami.dz]
  ring

theorem schwartzDbar_apply (f : 𝓢(ℂ,ℂ)) (z : ℂ) :
    schwartzDbar f z = Surface.Beltrami.dbar (fderiv ℝ (f : ℂ → ℂ) z) := by
  simp only [schwartzDbar,smul_apply,add_apply,SchwartzMap.lineDerivOp_apply,
    f.differentiable.differentiableAt.lineDeriv_eq_fderiv,smul_eq_mul,Surface.Beltrami.dbar]
  ring

private theorem inner_one (z : ℂ) : inner ℝ z (1:ℂ) = z.re := by
  simp [Complex.inner]
private theorem inner_I (z : ℂ) : inner ℝ z I = z.im := by
  simp [Complex.inner,Complex.mul_re]

private theorem fourier_line (f : 𝓢(ℂ,ℂ)) (a z : ℂ) :
    (𝓕 (∂_{a} f)) z = (2 * (Real.pi:ℂ) * I) * (inner ℝ z a : ℂ) * (𝓕 f) z := by
  rw [SchwartzMap.fourier_lineDerivOp_eq,smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (g := fun x : ℂ => inner ℝ x a)
      (((innerSL ℝ).flip a).hasTemperateGrowth)]
  simp only [smul_eq_mul,Complex.real_smul]
  ring

theorem fourier_schwartzDbar (f : 𝓢(ℂ,ℂ)) (z : ℂ) :
    (𝓕 (schwartzDbar f)) z = (Real.pi:ℂ) * I * z * (𝓕 f) z := by
  simp only [schwartzDbar,FourierTransform.fourier_smul,FourierTransform.fourier_add,
    smul_apply,add_apply,smul_eq_mul,fourier_line,inner_one,inner_I]
  calc
    _ = (Real.pi:ℂ) * I * (↑z.re + ↑z.im * I) * (𝓕 f) z := by ring
    _ = _ := by rw [Complex.re_add_im]

theorem fourier_schwartzDz (f : 𝓢(ℂ,ℂ)) (z : ℂ) :
    (𝓕 (schwartzDz f)) z = (Real.pi:ℂ) * I * conj z * (𝓕 f) z := by
  simp only [schwartzDz,FourierTransform.fourier_smul,FourierTransform.fourier_sub,
    smul_apply,sub_apply,smul_eq_mul,fourier_line,inner_one,inner_I]
  calc
    _ = (Real.pi:ℂ) * I * (↑z.re - ↑z.im * I) * (𝓕 f) z := by ring
    _ = _ := by
      congr 2
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- The L² multiplier sends ∂̄f to ∂f, on actual Schwartz test functions. -/
theorem beurling_schwartz (f : 𝓢(ℂ,ℂ)) :
    beurlingL2 ((schwartzDbar f).toLp 2 volume) =
      (schwartzDz f).toLp 2 volume := by
  apply fourierL2.injective
  rw [beurlingL2_apply,LinearIsometryEquiv.apply_symm_apply]
  have a : fourierL2 ((schwartzDbar f).toLp 2 volume) = (𝓕 (schwartzDbar f)).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq _
  have b : fourierL2 ((schwartzDz f).toLp 2 volume) = (𝓕 (schwartzDz f)).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq _
  rw [a,b]
  apply Lp.ext
  filter_upwards [multiplication_ae 2 symbolCoeff ((𝓕 (schwartzDbar f)).toLp 2 volume),symbolCoeff_ae,
    (𝓕 (schwartzDbar f)).coeFn_toLp (p := 2) (by norm_num) volume,
    (𝓕 (schwartzDz f)).coeFn_toLp (p := 2) (by norm_num) volume] with z e h a b
  rw [e,h,a,b,fourier_schwartzDbar,fourier_schwartzDz]
  by_cases nz : z = 0
  · simp [nz,beurlingSymbol]
  · rw [beurlingSymbol,ite_eq_right nz]
    field_simp

end Quasiconformal.AhlforsBers
end
