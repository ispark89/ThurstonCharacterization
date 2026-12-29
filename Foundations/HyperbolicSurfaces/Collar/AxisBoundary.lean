/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.AxisCrosscut
public import Foundations.HyperbolicSurfaces.Collar.AxisSeparation
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section
open HyperbolicSurface.Representatives
/-! # Compactification of a complete disk lift and its translates. -/
open Set Function Filter Topology Complex
open scoped Manifold ContDiff unitInterval ComplexConjugate
noncomputable section
namespace Surface.Collar.Holonomy
open Bands Polar

/-- Extend a real-parameterized curve with two ideal limits to a
continuous crosscut on the closed interval, constant beyond its ends. -/
theorem compactify_path {v : ℝ → ℂ} {l r : ℂ} (cv : Continuous v)
    (lo : Tendsto v atBot (𝓝 l)) (hi : Tendsto v atTop (𝓝 r)) :
    ∃ B : ℝ → ℂ, Continuous B ∧ B (-1) = l ∧ B 1 = r ∧
      (∀ t ∈ Ioo (-1:ℝ) 1, B t = v (Real.artanh t)) ∧
      B '' Ioo (-1) 1 = range v ∧
      (∀ t, B t = l ∨ B t = r ∨ ∃ s, B t = v s) := by
  let B (t : ℝ) := if t ≤ -1 then l else if 1 ≤ t then r else v (Real.artanh t)
  have bn : B (-1) = l := by simp [B]
  have bp : B 1 = r := by norm_num [B]
  have inside (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : B t = v (Real.artanh t) := by
    simp [B,not_le.mpr ht.1,not_le.mpr ht.2]
  have ac : ContinuousOn Real.artanh (Ioo (-1:ℝ) 1) := by
    have h : ContinuousOn (fun x : ℝ => (1/2:ℝ)*Real.log ((1+x)/(1-x))) (Ioo (-1:ℝ) 1) := by
      apply continuousOn_const.mul
      apply ContinuousOn.log
      · exact (continuous_const.add continuous_id).continuousOn.div
          (continuous_const.sub continuous_id).continuousOn (fun x hx => sub_ne_zero.mpr hx.2.ne')
      · exact fun x hx => (div_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
    exact h.congr (fun x hx => Real.artanh_eq_half_log ⟨hx.1.le,hx.2.le⟩)
  have left : ContinuousAt B (-1) := by
    rw [Metric.continuousAt_iff,bn]
    intro ε hε
    obtain ⟨N,hN⟩ := (Metric.tendsto_atTop (β := ℝᵒᵈ)).mp lo ε hε
    refine ⟨Real.tanh N+1,by linarith [Real.neg_one_lt_tanh N],?_⟩
    intro t ht
    rw [Real.dist_eq,abs_lt] at ht
    by_cases h : t ≤ -1
    · simpa [B,h] using hε
    have tN : t < Real.tanh N := by linarith [ht.2]
    have ti : t ∈ Ioo (-1:ℝ) 1 := ⟨lt_of_not_ge h,tN.trans (Real.tanh_lt_one N)⟩
    rw [inside t ti]
    apply hN
    rw [← Real.artanh_tanh N]
    exact (Real.artanh_le_artanh_iff ti ⟨Real.neg_one_lt_tanh N,Real.tanh_lt_one N⟩).mpr tN.le
  have right : ContinuousAt B 1 := by
    rw [Metric.continuousAt_iff,bp]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hi ε hε
    refine ⟨1-Real.tanh N,sub_pos.mpr (Real.tanh_lt_one N),?_⟩
    intro t ht
    rw [Real.dist_eq,abs_lt] at ht
    by_cases h : 1 ≤ t
    · have no : ¬ t ≤ -1 := by linarith
      simpa [B,no,h] using hε
    have tN : Real.tanh N < t := by linarith [ht.1]
    have ti : t ∈ Ioo (-1:ℝ) 1 := ⟨(Real.neg_one_lt_tanh N).trans tN,lt_of_not_ge h⟩
    rw [inside t ti]
    apply hN
    rw [← Real.artanh_tanh N]
    exact (Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh N,Real.tanh_lt_one N⟩ ti).mpr tN.le
  have cB : Continuous B := by
    apply continuous_iff_continuousAt.mpr
    intro t
    rcases lt_trichotomy t (-1) with h|rfl|h
    · apply (continuousAt_const (y:=l)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with x hx
      simp [B,le_of_lt hx]
    · exact left
    rcases lt_trichotomy t 1 with h'|rfl|h'
    · exact ((cv.comp_continuousOn ac).congr inside).continuousAt
        (isOpen_Ioo.mem_nhds ⟨h,h'⟩)
    · exact right
    · apply (continuousAt_const (y:=r)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h'] with x hx
      have no : ¬ x ≤ -1 := by have hx' : 1 < x := hx; linarith
      simp [B,no,le_of_lt hx]
  refine ⟨B,cB,bn,bp,inside,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨Real.artanh t,(inside t ht).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨Real.tanh t,⟨Real.neg_one_lt_tanh t,Real.tanh_lt_one t⟩,
        (inside _ ⟨Real.neg_one_lt_tanh t,Real.tanh_lt_one t⟩).trans (congrArg v (Real.artanh_tanh t))⟩
  · intro t
    unfold B
    split_ifs <;> aesop

namespace U

/-- A disk Möbius transformation is regular up to the unit circle. -/
theorem den_ne_closed {m : U} (hm : m.valid) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    m.den z ≠ 0 := by
  intro e
  have q : conj m.b * z = -conj m.a := eq_neg_of_add_eq_zero_left e
  have n := congrArg norm q
  rw [norm_mul, norm_conj, norm_neg,norm_conj] at n
  have h : ‖m.a‖ ≤ ‖m.b‖ := by
    rw [← n]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  have h' : normSq m.a ≤ normSq m.b := by
    rw [← Complex.sq_norm,← Complex.sq_norm]
    nlinarith [norm_nonneg m.a,norm_nonneg m.b]
  unfold valid at hm
  linarith

/-- Boundary points remain boundary points. -/
theorem maps_boundary {m : U} (hm : m.valid) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖m.act z‖ = 1 := by
  have d := normSq_pos.mpr (den_ne_closed hm hz.le)
  have zn : normSq z = 1 := by rw [← Complex.sq_norm,hz]; norm_num
  have e := norm_eq hm z
  rw [zn,sub_self,sub_eq_zero] at e
  have h : normSq (m.act z) = 1 := by
    rw [act,normSq_div,← e,div_self d.ne']
  rw [← Complex.sq_norm] at h
  nlinarith [norm_nonneg (m.act z)]

/-- Formula for the imaginary part on the real diameter and its endpoints. -/
theorem real_im {m : U} {x : ℝ} (d : m.den (x:ℂ) ≠ 0) :
    (m.act (x:ℂ)).im * normSq (m.den (x:ℂ)) =
      (P m * (1+x^2) + 2*Q m*x)/2 := by
  rw [act,div_im,← sub_div,div_mul_cancel₀ _ (normSq_pos.mpr d).ne']
  simp only [den,P,Q,add_re,add_im,conj_re,conj_im,mul_re,mul_im,ofReal_re,ofReal_im,
    mul_zero,sub_zero]
  ring

theorem alternating {m : U} (hm : m.valid) (h : R m ^ 2 < 1) :
    (m.act (-1)).im * (m.act 1).im < 0 := by
  have n : ‖(-1:ℂ)‖ ≤ 1 := by simp
  have p : ‖(1:ℂ)‖ ≤ 1 := by simp
  have dn := den_ne_closed hm n
  have dp := den_ne_closed hm p
  have E := real_im (m:=m) (x:=-1) (by simpa using dn)
  have F := real_im (m:=m) (x:=1) (by simpa using dp)
  norm_num at E F
  have l : (P m-Q m)*(P m+Q m) < 0 := by nlinarith [R_id hm]
  have e : ((m.act (-1)).im * (m.act 1).im) *
      (normSq (m.den (-1)) * normSq (m.den 1)) < 0 := by
    calc
      _ = ((m.act (-1)).im * normSq (m.den (-1))) *
          ((m.act 1).im * normSq (m.den 1)) := by ring
      _ = (P m-Q m)*(P m+Q m) := by rw [E,F]; ring
      _ < 0 := l
  exact neg_of_mul_neg_left e (mul_nonneg (normSq_nonneg _) (normSq_nonneg _))

end U
end Surface.Collar.Holonomy
end
