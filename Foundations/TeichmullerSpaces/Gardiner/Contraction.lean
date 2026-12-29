/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section
/-! # Hamilton--Krushkal: a uniform decrease of the Beltrami norm

The relative coefficient of two solutions has modulus
| (x-s)/(1-conj(s)*x) |.  A tangent s = t(x-y) + o(t), where |y| is
bounded strictly below the extremal norm k, decreases that modulus by
a uniform amount.  No pointwise attainment of the essential supremum
is assumed. -/
open Complex
open scoped ComplexConjugate

namespace Teichmuller.Gardiner

theorem normSq_difference (x s : ℂ) (k : ℝ) :
    k^2 * ‖1 - conj s * x‖^2 - ‖x-s‖^2 =
      k^2 - ‖x‖^2 + 2*(1-k^2)*(conj x * s).re +
        (k^2*‖x‖^2-1)*‖s‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im]
  ring

/-- A uniform positive gap in the squared ratio, for every pair of
coefficients with bounds k and l and a controlled first-order error. -/
theorem decrease_gap {k l t : ℝ} (hk : 0 < k) (hk' : k < 1)
    (hl : 0 ≤ l) (hl' : l < k)
    (ht : 0 < t) (ht' : t ≤ 1/4)
    (ht'' : 9*t ≤ (1-k^2)*k*(k-l)/2)
    {x y s : ℂ} (hx : ‖x‖ ≤ k) (hy : ‖y‖ ≤ l)
    (err : ‖s - (t:ℂ)*(x-y)‖ ≤ t*(k-l)/2) :
    t*(1-k^2)*k*(k-l)/2 ≤
      k^2 * ‖1-conj s*x‖^2 - ‖x-s‖^2 := by
  let e := s - (t:ℂ)*(x-y)
  have he : ‖e‖ ≤ t*(k-l)/2 := err
  have hse : s = (t:ℂ)*(x-y) + e := by dsimp [e]; ring
  have dxy := norm_sub_le x y
  have hs : ‖s‖ ≤ 3*t := by
    calc
      ‖s‖ ≤ t * (‖x‖+‖y‖) + ‖e‖ := by
        calc
          ‖s‖ ≤ ‖(t:ℂ)*(x-y)‖ + ‖e‖ := by
            conv_lhs => rw [hse]
            exact norm_add_le _ _
          _ ≤ t*(‖x‖+‖y‖)+‖e‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
            exact add_le_add (mul_le_mul_of_nonneg_left dxy ht.le) le_rfl
      _ ≤ t*(k+l) + t*(k-l)/2 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hx hy) ht.le) he
      _ ≤ 3*t := by
        have a := mul_le_mul_of_nonneg_left (show k+l ≤ 2 by linarith) ht.le
        have b := mul_le_mul_of_nonneg_left (show k-l ≤ 2 by linarith) ht.le
        linarith
  have hxy : (conj x * y).re ≤ k*l := by
    calc
      _ ≤ ‖conj x * y‖ := Complex.re_le_norm _
      _ = ‖x‖*‖y‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ k*l := mul_le_mul hx hy (norm_nonneg _) hk.le
  have hxe : -(t*k*(k-l)/2) ≤ (conj x * e).re := by
    have b : ‖conj x * e‖ ≤ k*(t*(k-l)/2) := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul hx he (norm_nonneg _) hk.le
    have r := Complex.re_le_norm (-(conj x * e))
    rw [Complex.neg_re,norm_neg] at r
    linarith
  have hre : t*(‖x‖^2-k*l) - t*k*(k-l)/2 ≤ (conj x * s).re := by
    rw [hse]
    have h : (conj x * ((t:ℂ)*(x-y)+e)).re =
        t*(‖x‖^2-(conj x*y).re)+(conj x*e).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h]
    linarith [mul_le_mul_of_nonneg_left hxy ht.le]
  have kk : 0 ≤ 1-k^2 := by nlinarith
  have xx : ‖x‖^2 ≤ k^2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have ss : ‖s‖^2 ≤ (3*t)^2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have a := mul_le_mul_of_nonneg_left hre (show 0 ≤ 2*(1-k^2) by positivity)
  have b : -‖s‖^2 ≤ (k^2*‖x‖^2-1)*‖s‖^2 := by
    have c : 0 ≤ k^2*‖x‖^2*‖s‖^2 := by positivity
    linarith
  have c : 0 ≤ (1-2*t*(1-k^2))*(k^2-‖x‖^2) := by
    apply mul_nonneg _ (sub_nonneg.mpr xx)
    have d : 2*t*(1-k^2) ≤ 2*t := by nlinarith [mul_nonneg ht.le (sq_nonneg k)]
    linarith
  have d := mul_le_mul_of_nonneg_right ht'' ht.le
  rw [normSq_difference]
  nlinarith only [a,b,c,d,ss]

/-- The same gap gives a single strict upper bound for the relative
coefficient, independent of the point and of the choice of x,y,s. -/
theorem uniform_decrease {k l t : ℝ} (hk : 0 < k) (hk' : k < 1)
    (hl : 0 ≤ l) (hl' : l < k) (ht : 0 < t) (ht' : t ≤ 1/4)
    (ht'' : 9*t ≤ (1-k^2)*k*(k-l)/2) :
    ∃ r : ℝ, 0 ≤ r ∧ r < k ∧
      ∀ x y s : ℂ, ‖x‖ ≤ k → ‖y‖ ≤ l →
        ‖s - (t:ℂ)*(x-y)‖ ≤ t*(k-l)/2 →
        ‖(x-s)/(1-conj s*x)‖ ≤ r := by
  let c := t*(1-k^2)*k*(k-l)/2
  have hkk : 0 < 1-k^2 := by nlinarith
  have cp : 0 < c := by
    dsimp [c]
    positivity
  let r := Real.sqrt (max 0 (k^2-c/4))
  have rr : r^2 = max 0 (k^2-c/4) := Real.sq_sqrt (le_max_left _ _)
  have rn : 0 ≤ r := Real.sqrt_nonneg _
  have rk : r < k := by
    have q : r^2 < k^2 := by rw [rr]; exact max_lt (by positivity) (by linarith)
    nlinarith
  refine ⟨r,rn,rk,fun x y s hx hy err => ?_⟩
  have gap : c ≤ k^2 * ‖1-conj s*x‖^2 - ‖x-s‖^2 :=
    decrease_gap hk hk' hl hl' ht ht' ht'' hx hy err
  have hs : ‖s‖ ≤ 3*t := by
    have e : s = (t:ℂ)*(x-y)+(s-(t:ℂ)*(x-y)) := by ring
    calc
      ‖s‖ ≤ t*(‖x‖+‖y‖) + t*(k-l)/2 := by
        calc
          ‖s‖ ≤ ‖(t:ℂ)*(x-y)‖ + ‖s-(t:ℂ)*(x-y)‖ := by
            conv_lhs => rw [e]
            exact norm_add_le _ _
          _ ≤ t*(‖x‖+‖y‖) + t*(k-l)/2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
            exact add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le) err
      _ ≤ t*(k+l) + t*(k-l)/2 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hx hy) ht.le) le_rfl
      _ ≤ 3*t := by
        have a := mul_le_mul_of_nonneg_left (show k+l ≤ 2 by linarith) ht.le
        have b := mul_le_mul_of_nonneg_left (show k-l ≤ 2 by linarith) ht.le
        linarith
  have hd : ‖1-conj s*x‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖conj s*x‖ := norm_sub_le _ _
      _ = 1+‖s‖*‖x‖ := by rw [norm_one,norm_mul,Complex.norm_conj]
      _ ≤ 2 := by
        have h := mul_le_mul hs hx (norm_nonneg _) (show 0 ≤ 3*t by positivity)
        have q : 3*t*k ≤ 1 := by
          have a := mul_le_mul_of_nonneg_right hk'.le (show 0 ≤ 3*t by positivity)
          linarith
        linarith
  have hdpos : 0 < ‖1-conj s*x‖ := by
    by_contra! h
    have z := le_antisymm h (norm_nonneg _)
    rw [z] at gap
    nlinarith [sq_nonneg ‖x-s‖]
  have hds : ‖1-conj s*x‖^2 ≤ 4 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hds (show 0 ≤ c/4 by positivity)
  have hnum : ‖x-s‖^2 ≤ (k^2-c/4)*‖1-conj s*x‖^2 := by nlinarith
  have hr : k^2-c/4 ≤ r^2 := by rw [rr]; exact le_max_right _ _
  have b := hnum.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  rw [norm_div,div_le_iff₀ hdpos]
  nlinarith [mul_nonneg rn hdpos.le, norm_nonneg (x-s)]

end Teichmuller.Gardiner
