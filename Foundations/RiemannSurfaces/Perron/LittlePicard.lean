/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.BlochBound
public import Mathlib.Analysis.SpecialFunctions.Arcosh
@[expose] public section
open Topology Filter Set Metric Complex
noncomputable section
namespace Uniformization.Perron

lemma entire_log {f : ℂ → ℂ} (d : Differentiable ℂ f) (nz : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, cexp (g z) = f z := by
  obtain ⟨L,l⟩ := (d.deriv.div d nz).isExactOn_univ
  have h (w) : HasDerivAt (fun t => f t * cexp (-L t)) 0 w := by
    convert (d w).hasDerivAt.mul (l w trivial).neg.cexp using 1
    simp only [Pi.div_apply]
    field_simp [nz w]
    ring
  refine ⟨fun z => log (f 0) - L 0 + L z,
    fun z => (l z trivial).differentiableAt.const_add _,?_⟩
  intro z
  have a := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) 0 z
  rw [exp_add,sub_eq_add_neg,exp_add,exp_log (nz 0),a, mul_assoc,←exp_add,
    neg_add_cancel,exp_zero,mul_one]

lemma entire_acosh {f : ℂ → ℂ} (d : Differentiable ℂ f) (nz : ∀ z, f z ^ 2 ≠ 1) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, cosh (g z) = f z := by
  obtain ⟨L,l,a⟩ := entire_log ((d.pow 2).sub_const 1) (fun z => sub_ne_zero.mpr (nz z))
  let S := fun z => cexp (L z / 2)
  have q z : S z ^ 2 = f z ^ 2 - 1 := by
    unfold S
    rw [sq,←exp_add,add_halves,a,Pi.pow_apply]
  have b z : (f z + S z) * (f z - S z) = 1 := by rw [←sq_sub_sq,q]; ring
  obtain ⟨g,dg,h⟩ := entire_log (d.add (l.div_const 2).cexp)
    (fun z => left_ne_zero_of_mul (show (f z + S z) * (f z - S z) ≠ 0 by rw [b]; exact one_ne_zero))
  refine ⟨g,dg,fun z => ?_⟩
  change (cexp (g z) + cexp (-g z))/2 = _
  rw [exp_neg,show cexp (g z) = f z + S z from h z,inv_eq_of_mul_eq_one_right (b z)]
  ring

lemma cosh_mesh (x : ℝ) : ∃ y : ℝ, |y-x| ≤ 3 ∧ ∃ n : ℤ, Real.cosh y = n := by
  suffices ∀ t : ℝ, 0 ≤ t → ∃ y : ℝ, |y-t| ≤ 3 ∧ ∃ n : ℤ, Real.cosh y = n by
    rcases le_total 0 x with h|h
    · exact this x h
    obtain ⟨y,a,n,b⟩ := this (-x) (neg_nonneg.mpr h)
    exact ⟨-y,by rw [show -y-x = -(y- -x) by ring,abs_neg]; exact a,n,by rw [Real.cosh_neg,b]⟩
  intro t ht
  let n := ⌈Real.cosh t⌉₊
  have a : Real.cosh t ≤ n := Nat.le_ceil _
  have b := (Real.one_le_cosh t).trans a
  have u : (n:ℝ) ≤ Real.cosh (t+3) := by
    have v : 2 ≤ Real.cosh 3 := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp 3,Real.exp_pos (-3)]
    rw [Real.cosh_add]
    have l : (n:ℝ) < Real.cosh t + 1 := Nat.ceil_lt_add_one (Real.cosh_pos t).le
    nlinarith [Real.one_le_cosh t,mul_nonneg (Real.sinh_nonneg_iff.mpr ht)
      (Real.sinh_nonneg_iff.mpr (by norm_num : (0:ℝ) ≤ 3))]
  refine ⟨Real.arcosh n,?_,n,by rw [Real.cosh_arcosh b]; simp⟩
  have lo := (Real.arcosh_le_arcosh (Real.cosh_pos t) (by linarith)).mpr a
  have hi := (Real.arcosh_le_arcosh (by linarith) (Real.cosh_pos _)).mpr u
  rw [Real.arcosh_cosh ht] at lo
  rw [Real.arcosh_cosh (by linarith)] at hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma mesh (z : ℂ) : ∃ v : ℂ, ‖v‖ ≤ 3 + 2*Real.pi ∧ ∃ n : ℤ, cosh (z+v) = n := by
  obtain ⟨y,a,n,b⟩ := cosh_mesh z.re
  let k := ⌊z.im / (2*Real.pi)⌋
  have p : 0 < 2*Real.pi := by positivity
  have l : (k:ℝ) * (2*Real.pi) ≤ z.im := (le_div_iff₀ p).mp (Int.floor_le _)
  have u : z.im < ((k:ℝ)+1) * (2*Real.pi) := (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
  refine ⟨(y:ℂ) + k • period - z,?_,n,?_⟩
  · apply (norm_le_abs_re_add_abs_im _).trans
    simp only [period,zsmul_eq_mul,sub_re,sub_im,add_re,add_im,mul_re,mul_im,
      I_re,I_im,ofReal_re,ofReal_im,intCast_re,intCast_im,re_ofNat,im_ofNat,
      mul_zero,mul_one,zero_mul,zero_add,add_zero,sub_zero]
    exact add_le_add a (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [add_sub_cancel,show cosh ((y:ℂ) + k • period) = _ from cosh_periodic.zsmul k _,
    ←ofReal_cosh,b,ofReal_intCast]

theorem little_picard {f : ℂ → ℂ} (d : Differentiable ℂ f)
    (nz : ∀ z, f z ≠ 0) (ne : ∀ z, f z ≠ 1) (x y : ℂ) : f x = f y := by
  obtain ⟨L,l,h⟩ := entire_log d nz
  let g := fun z => L z / period
  have avoid (z : ℂ) (n : ℤ) : g z ≠ n := by
    intro q
    have b := (div_eq_iff period_ne).mp q
    apply ne z
    rw [←h z,b]
    exact exp_int_mul_two_pi_mul_I n
  have a (z) : g z ^ 2 ≠ 1 := by
    intro e
    rcases sq_eq_one_iff.mp e with b|b
    · exact avoid z 1 (by simpa using b)
    exact avoid z (-1) (by simpa using b)
  obtain ⟨H,dH,c⟩ := entire_acosh (l.div_const period) a
  have zero (z : ℂ) : deriv H z = 0 := by
    by_contra n
    have p := norm_pos_iff.mpr n
    let K := 3 + 2*Real.pi
    have kp : 0 < K := by unfold K; positivity
    let r := (48*K+1) / ‖deriv H z‖
    have rp : 0 < r := by unfold r; positivity
    have b : r * ‖deriv H z‖ ≤ 48 * K := by
      apply bloch_omitted kp.le rp (fun w _ => dH.analyticAt w)
      intro w _
      obtain ⟨v,u,k,b⟩ := mesh (H w)
      refine ⟨v,u,fun t _ q => avoid t k ?_⟩
      exact (c t).symm.trans ((congrArg cosh q).trans b)
    unfold r at b
    rw [div_mul_cancel₀ _ p.ne'] at b
    linarith
  have e : g x = g y := (c x).symm.trans
    ((congrArg cosh (is_const_of_deriv_eq_zero dH zero x y)).trans (c y))
  rw [←h x,←h y,(div_left_inj₀ period_ne).mp e]
end Uniformization.Perron
