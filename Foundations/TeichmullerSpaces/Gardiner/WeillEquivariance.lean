/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.WeillCayley
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
@[expose] public section
open scoped ComplexConjugate MatrixGroups UpperHalfPlane
open UpperHalfPlane
noncomputable section
namespace Teichmuller.Gardiner.Weill

theorem aw_norm (φ : ℂ → ℂ) (z : ℂ) :
    ‖aw φ z‖ = 2 * z.im^2 * ‖φ (conj z)‖ := by
  rw [aw,norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg z.im),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem equivariant {φ : ℂ → ℂ} {z u d : ℂ} (nz : d ≠ 0)
    (ht : u.im = ‖d‖ * z.im)
    (auto : φ (conj z) = φ (conj u) * (conj d)^2) :
    aw φ z = aw φ u * conj d / d := by
  rw [aw,aw,auto,ht,mul_pow,← Complex.normSq_eq_norm_sq]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
  field_simp

def action (g : GL (Fin 2) ℝ) (z : ℂ) : ℂ := ↑(g • ofComplex z)

theorem equivariant_gl {φ : ℂ → ℂ} {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) (z : ℍ)
    (auto : φ (conj (z:ℂ)) = φ (conj ((g • z : ℍ):ℂ)) * (conj (deriv (action g) z))^2) :
    aw φ z = aw φ ((g • z : ℍ):ℂ) * conj (deriv (action g) z) / deriv (action g) z := by
  apply equivariant (z.deriv_smul_ne_zero hg) _ auto
  change (g • z).im = _ * z.im
  rw [im_smul_eq_div_normSq,deriv_smul hg,norm_div,norm_pow,Complex.norm_real,
    Complex.normSq_eq_norm_sq]
  change |g.val.det| * z.im / _ = _
  rw [Real.norm_eq_abs]
  ring

end Teichmuller.Gardiner.Weill
end
