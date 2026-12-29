/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.WeightedDisk
public import Foundations.TeichmullerSpaces.Gardiner.BersIntegration
public import Mathlib.Analysis.Calculus.Deriv.Star
@[expose] public section
open Set Filter Topology MeasureTheory Metric Surface Surface.FiniteType
open scoped ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner.Weill

def C (w t : ℂ) := w + (conj w - w)/(1-t)
def J (w t : ℂ) := (conj w - w)/(1-t)^2

theorem den {t : ℂ} (ht : t ∈ ball (0:ℂ) 1) : 1-t ≠ 0 := by
  intro e
  simp [← sub_eq_zero.mp e] at ht

theorem gap {w : ℂ} (hw : w.im < 0) : conj w - w ≠ 0 := by
  intro e
  have h := congrArg Complex.im (sub_eq_zero.mp e)
  simp at h
  linarith

theorem height (w : ℂ) {t : ℂ} (ht : t ∈ ball (0:ℂ) 1) :
    (C w t).im * ‖1-t‖^2 = -w.im * (1-‖t‖^2) := by
  have ne : Complex.normSq (1-t) ≠ 0 := by simp [den ht]
  rw [C,Complex.add_im,Complex.div_im,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  field_simp
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.one_re,Complex.one_im]
  ring

theorem maps {w : ℂ} (hw : w.im < 0) : MapsTo (C w) (ball 0 1) Collar.halfPlane := by
  intro t ht
  have lt := mem_ball_zero_iff.mp ht
  have pos : 0 < 1 - ‖t‖^2 := by nlinarith [norm_nonneg t]
  exact pos_of_mul_pos_left ((height w ht).symm ▸ mul_pos (neg_pos.mpr hw) pos :
    0 < (C w t).im * ‖1-t‖^2) (sq_nonneg _)

theorem image {w : ℂ} (hw : w.im < 0) : C w '' ball 0 1 = Collar.halfPlane := by
  refine Subset.antisymm (maps hw).image_subset ?_
  intro z hz
  have p : 0 < z.im := hz
  have nz : z-w ≠ 0 := sub_ne_zero.mpr (by intro e; rw [e] at p; linarith)
  refine ⟨(z-conj w)/(z-w),?_,?_⟩
  · rw [mem_ball_zero_iff,norm_div,div_lt_one (norm_pos_iff.mpr nz)]
    have e : ‖z-conj w‖^2 < ‖z-w‖^2 := by
      simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.conj_re,Complex.conj_im]
      nlinarith [mul_neg_of_pos_of_neg p hw]
    nlinarith [norm_nonneg (z-w)]
  · rw [C,show 1-(z-conj w)/(z-w) = (conj w-w)/(z-w) by field_simp; ring]
    have := gap hw
    field_simp
    ring

theorem inj {w : ℂ} (hw : w.im < 0) : InjOn (C w) (ball 0 1) := by
  intro a ha b hb eq
  have e := (div_eq_div_iff (den ha) (den hb)).mp (add_left_cancel eq)
  exact (sub_right_inj.mp (mul_left_cancel₀ (gap hw) e)).symm

theorem derivC (w : ℂ) {t : ℂ} (ht : t ∈ ball (0:ℂ) 1) : HasDerivAt (C w) (J w t) t := by
  convert (((hasDerivAt_const t (conj w-w)).div ((hasDerivAt_id' t).const_sub 1) (den ht)).const_add w) using 1
  · rfl
  · simp [J]

def aw (φ : ℂ → ℂ) (z : ℂ) : ℂ := (-2 * z.im^2 : ℝ) • φ (conj z)
def pull (φ : ℂ → ℂ) (w t : ℂ) : ℂ := conj (φ (conj (C w t))) / (1-t)^4

theorem pull_hol {φ : ℂ → ℂ} (hol : DifferentiableOn ℂ φ lowerDomain)
    {w : ℂ} (hw : w.im < 0) : DifferentiableOn ℂ (pull φ w) (ball 0 1) := by
  intro t ht
  have p : 0 < (C w t).im := maps hw ht
  have m : conj (C w t) ∈ lowerDomain := by simp [lowerDomain,p]
  have a := (hol.differentiableAt (lower_open.mem_nhds m)).conj_conj
  rw [starRingEnd_self_apply] at a
  exact ((a.comp t (derivC w ht).differentiableAt).div
    ((((hasDerivAt_id' t).const_sub 1).pow 4).differentiableAt) (pow_ne_zero _ (den ht))).differentiableWithinAt

theorem factor {w t : ℂ} (ht : t ∈ ball (0:ℂ) 1) :
    ‖J w t‖^2 * (-2 * (C w t).im^2) =
      (-1/2:ℝ) * (1-‖t‖^2)^2 * (16*w.im^4) / (‖1-t‖^2)^4 := by
  have g : ‖conj w - w‖^2 = 4*w.im^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  rw [J,norm_div,norm_pow,div_pow,g]
  have ne := norm_ne_zero_iff.mpr (den ht)
  rw [show (C w t).im = -w.im * (1-‖t‖^2) / ‖1-t‖^2 from
    (eq_div_iff (pow_ne_zero _ ne)).mpr (height w ht)]
  field_simp
  ring

theorem change_kernel (φ : ℂ → ℂ) {w t : ℂ} (hw : w.im < 0) (ht : t ∈ ball (0:ℂ) 1) :
    ‖J w t‖^2 • (aw φ (C w t) / (C w t - w)^4) =
      (-1/2:ℝ) • conj (weightedDisk (pull φ w) t) := by
  rw [aw,← smul_div_assoc,smul_smul,factor ht,weightedDisk,pull]
  simp only [Complex.real_smul,map_mul,map_div₀,map_pow,Complex.conj_ofReal,starRingEnd_self_apply]
  push_cast
  have e : (conj w - w)^4 = 16*(w.im:ℂ)^4 := by
    rw [show conj w - w = -2*w.im*Complex.I by apply Complex.ext <;> simp; ring,mul_pow]
    norm_num [show Complex.I^4 = 1 by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num]
    ring
  rw [show C w t - w = (conj w-w)/(1-t) by simp [C],div_pow,e,
    ← Complex.ofReal_pow ‖1-t‖ 2,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  have n := den ht
  have nc := (map_ne_zero (starRingEnd ℂ)).mpr n
  have nw : (w.im : ℂ) ≠ 0 := by exact_mod_cast hw.ne
  field_simp
private theorem det_complex (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖^2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.normSq_apply]

theorem reproduce {φ : ℂ → ℂ} (hol : DifferentiableOn ℂ φ lowerDomain)
    {w : ℂ} (hw : w.im < 0)
    (hi : IntegrableOn (fun z => aw φ z / (z-w)^4) Collar.halfPlane) :
    -(6/(Real.pi:ℂ)) * (∫ z in Collar.halfPlane, aw φ z / (z-w)^4) = φ w := by
  let F (t : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (J w t)).restrictScalars ℝ
  let G (z : ℂ) := aw φ z / (z-w)^4
  let U := ball (0:ℂ) 1
  let B := weightedDisk (pull φ w)
  have de (t : ℂ) (ht : t ∈ U) : HasFDerivWithinAt (C w) (F t) U t :=
    ((derivC w ht).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have e : EqOn (fun t => |(F t).det| • G (C w t)) (fun t => (-1/2:ℝ) • conj (B t)) U := by
    intro t ht
    dsimp only
    rw [show (F t).det = _ from det_complex _,abs_of_nonneg (sq_nonneg _)]
    exact change_kernel φ hw ht
  have a : IntegrableOn G (C w '' U) := by rw [image hw]; exact hi
  have b := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_ball de (inj hw) G).mp a
  have c : IntegrableOn (fun t => (-1/2:ℝ) • conj (B t)) U :=
    b.congr_fun e measurableSet_ball
  have i : IntegrableOn B U := by
    have h := Complex.conjCLE.toContinuousLinearMap.integrable_comp (c.smul (-2:ℝ))
    apply h.congr
    filter_upwards with t
    simp only [Pi.smul_apply,smul_smul]
    norm_num
  change -(6/(Real.pi:ℂ)) * (∫ z in Collar.halfPlane, G z) = _
  rw [← image hw,integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball de (inj hw),
    setIntegral_congr_fun measurableSet_ball e,integral_smul,integral_conj,
    weighted_disk _ (pull_hol hol hw) i]
  norm_num [pull,C,Complex.real_smul]
  field_simp [Real.pi_ne_zero]
  rw [show conj (3:ℂ) = 3 by exact map_ofNat _ _]
  ring

end Teichmuller.Gardiner.Weill
end
