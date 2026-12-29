/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinFrame
@[expose] public section
/-! Radial normalization of a nonzero complex function and the negative-real crossing test for a localized ratio. -/
open Set Function Filter Topology Surface Thurston Metric
open scoped unitInterval ComplexConjugate
noncomputable section
namespace Surface.Epstein.Transport
open Surface.Curves
open Surface.Orientation

def phase (z : ℂ) := Circle.exp z.arg
theorem phase_formula (z : ℂ) : (‖z‖ : ℂ) * (phase z : ℂ) = z := by
  rw [phase,Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I]

theorem phase_cont {z : ℂ} (ne : z ≠ 0) : ContinuousAt phase z := by
  apply IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
  have a : ContinuousAt (fun x : ℂ => x / (‖x‖:ℂ)) z :=
    continuousAt_id.div continuousAt_id.norm.ofReal (by simpa using ne)
  apply a.congr
  filter_upwards [eventually_ne_nhds ne] with w hw
  change w / (‖w‖:ℂ) = (phase w : ℂ)
  exact (div_eq_iff (by simpa using hw : (‖w‖:ℂ) ≠ 0)).mpr
    ((phase_formula w).symm.trans (mul_comm _ _))

theorem phase_sign {z : ℂ} (n : z ≠ 0) :
    ((phase z : ℂ).im < 0 ↔ z.im < 0) ∧ (0 < (phase z : ℂ).im ↔ 0 < z.im) := by
  have e := congrArg Complex.im (phase_formula z)
  simp at e
  have a := mul_lt_mul_iff_right₀ (b:=(phase z : ℂ).im) (c:=0) (norm_pos_iff.mpr n)
  rw [mul_zero,e] at a
  exact ⟨a.symm,by rw [← e,mul_pos_iff_of_pos_left (norm_pos_iff.mpr n)]⟩

theorem negative_phase {z : ℂ} (n : z ≠ 0) :
    phase z = Circle.exp Real.pi ↔ z.im = 0 ∧ z.re < 0 := by
  have e : (Circle.exp Real.pi : ℂ) = -1 := by rw [Circle.coe_exp,Complex.exp_pi_mul_I]
  constructor
  · intro h
    have f := phase_formula z
    rw [h,e,mul_neg_one] at f
    have a := congrArg Complex.im f
    have b := congrArg Complex.re f
    simp at a b
    exact ⟨a.symm,by linarith [norm_pos_iff.mpr n]⟩
  · rintro ⟨a,b⟩
    have m : (z.re:ℂ) = z := Complex.ext rfl (by simp [a])
    have hz : ‖z‖ = -z.re := by
      calc
        _ = ‖(z.re:ℂ)‖ := congrArg norm m.symm
        _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg b]
    apply Subtype.ext
    apply mul_left_cancel₀ (show (‖z‖:ℂ) ≠ 0 by simpa using n)
    rw [phase_formula,e,mul_neg_one,hz,Complex.ofReal_neg,neg_neg,m]

theorem ratio_im (a b : ℝ) (z : ℂ) (r : ℝ) :
    (ratio a b z r).im = -(r*(b-a))*z.im / Complex.normSq (z-a-(r:ℂ)*(b-a)) := by
  rw [ratio,Complex.div_im]
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.sub_re,Complex.ofReal_re,
    Complex.mul_re,Complex.mul_im]
  ring

theorem ratio_cross {a b R : ℝ} (pa : 0 < a) (l : a < R) (h : R < b)
    (z : ℂ) (nz : ‖z‖ = R) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    (center : z = (R:ℂ) → r = 1) (n : ratio a b z r ≠ 0) :
    phase (ratio a b z r) = Circle.exp Real.pi ↔ z = (R:ℂ) := by
  rw [negative_phase n]
  constructor
  · rintro ⟨i,j⟩
    have pos : 0 < r := by
      refine lt_of_le_of_ne hr.1 ?_
      intro eq
      subst r
      have v : z - (a:ℂ) ≠ 0 := by intro v; simp [ratio,v] at n
      norm_num [ratio,div_self v] at j
    have iz : z.im = 0 := by
      rw [ratio_im] at i
      have ne : z-a-(r:ℂ)*(b-a) ≠ 0 := by intro e; simp [ratio,e] at n
      have t := (div_eq_zero_iff.mp i).resolve_right (Complex.normSq_pos.mpr ne).ne'
      exact (mul_eq_zero.mp t).resolve_left (neg_ne_zero.mpr (mul_pos pos (sub_pos.mpr (l.trans h))).ne')
    have re : 0 < z.re := by
      by_contra! neg
      rw [ratio,Complex.div_re] at j
      simp [iz] at j
      have den : z.re - a - r*(b-a) ≤ 0 := by nlinarith
      exact j.not_ge (div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) den)
        (Complex.normSq_nonneg _))
    have eq : (z.re:ℂ) = z := Complex.ext rfl (by simp [iz])
    have e := congrArg norm eq
    rw [Complex.norm_of_nonneg re.le,nz] at e
    exact eq.symm.trans (congrArg Complex.ofReal e)
  · intro e
    rw [center e,e,ratio,Complex.ofReal_one,show (R:ℂ)-a-(1:ℂ)*(b-a) = R-(b:ℂ) by ring]
    have eq : ((R:ℂ)-a)/(R-(b:ℂ)) = (((R-a)/(R-b):ℝ):ℂ) := by push_cast; rfl
    rw [eq,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,div_neg_of_pos_of_neg (by linarith) (by linarith)⟩
end Surface.Epstein.Transport
end
