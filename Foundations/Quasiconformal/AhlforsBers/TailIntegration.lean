/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.Truncation
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
/-! # Tonelli and power integrals for the two Marcinkiewicz tails. -/
open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

theorem tail_weight_swap (s : Set (ℝ × ℂ)) (hs : MeasurableSet s)
    (a : ℂ → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (ha : Measurable a) (hw : Measurable w) :
    (∫⁻ t in Ioi 0, (∫⁻ z in {z | (t,z) ∈ s}, a z) * w t) =
      ∫⁻ z, a z * ∫⁻ t in {t | (t,z) ∈ s} ∩ Ioi 0, w t := by
  let k (t : ℝ) (z : ℂ) := s.indicator (fun x => a x.2 * w x.1) (t,z)
  have km : Measurable (Function.uncurry k) :=
    ((ha.comp measurable_snd).mul (hw.comp measurable_fst)).indicator hs
  have left (t : ℝ) :
      (∫⁻ z in {z | (t,z) ∈ s}, a z) * w t = ∫⁻ z, k t z := by
    have ms : MeasurableSet {z | (t,z) ∈ s} := hs.preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_mul_const _ ha,← lintegral_indicator ms]
    apply lintegral_congr
    intro z
    by_cases h : (t,z) ∈ s <;> simp [k,h]
  have right (z : ℂ) :
      (∫⁻ t in Ioi 0, k t z) = a z * ∫⁻ t in {t | (t,z) ∈ s} ∩ Ioi 0, w t := by
    have ms : MeasurableSet {t | (t,z) ∈ s} := hs.preimage (measurable_id.prodMk measurable_const)
    rw [← lintegral_const_mul _ hw,← Measure.restrict_restrict ms,← lintegral_indicator ms]
    apply lintegral_congr
    intro t
    by_cases h : (t,z) ∈ s <;> simp [k,h]
  simp_rw [left,← right]
  exact lintegral_lintegral_swap km.aemeasurable

theorem tail_weight_measurable (s : Set (ℝ × ℂ)) (hs : MeasurableSet s)
    (a : ℂ → ℝ≥0∞) (w : ℝ → ℝ≥0∞) (ha : Measurable a) (hw : Measurable w) :
    Measurable (fun t => (∫⁻ z in {z | (t,z) ∈ s}, a z) * w t) := by
  let k (t : ℝ) (z : ℂ) := s.indicator (fun x => a x.2 * w x.1) (t,z)
  have km : Measurable (Function.uncurry k) :=
    ((ha.comp measurable_snd).mul (hw.comp measurable_fst)).indicator hs
  have e (t : ℝ) :
      (∫⁻ z in {z | (t,z) ∈ s}, a z) * w t = ∫⁻ z, k t z := by
    have ms : MeasurableSet {z | (t,z) ∈ s} := hs.preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_mul_const _ ha,← lintegral_indicator ms]
    apply lintegral_congr
    intro z
    by_cases h : (t,z) ∈ s <;> simp [k,h]
  simp_rw [e]
  exact km.lintegral_prod_right'

theorem power_lintegral_Ioc {q r : ℝ} (hq : -1 < q) (hr : 0 ≤ r) :
    (∫⁻ t in Ioc 0 r, ENNReal.ofReal (t^q)) =
      ENNReal.ofReal (r^(q+1)/(q+1)) := by
  have hi : IntegrableOn (fun t : ℝ => t^q) (Ioc 0 r) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) hq).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hr,integral_rpow (Or.inl hq),Real.zero_rpow (by linarith : q+1 ≠ 0),sub_zero]

theorem power_lintegral_Ioi {q r : ℝ} (hq : q < -1) (hr : 0 < r) :
    (∫⁻ t in Ioi r, ENNReal.ofReal (t^q)) =
      ENNReal.ofReal (-r^(q+1)/(q+1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hq hr)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg (hr.trans ht).le _),
    integral_Ioi_rpow_of_lt hq hr]

theorem low_tail_integral (F : PlaneLp 2) {p : ℝ} (hp : 1 < p) (hp' : p < 2) :
    (∫⁻ t in Ioi 0, (∫⁻ z in (highSet F t)ᶜ, ENNReal.ofReal (‖F z‖^2)) *
        ENNReal.ofReal (t^(p-3))) =
      ∫⁻ z, ENNReal.ofReal (‖F z‖^p/(2-p)) := by
  let s : Set (ℝ × ℂ) := {x | ‖F x.2‖ < x.1}
  have hs : MeasurableSet s := measurableSet_lt
    ((Lp.stronglyMeasurable F).measurable.norm.comp measurable_snd) measurable_fst
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t^(p-3))) := by fun_prop
  have h := tail_weight_swap s hs (fun z => ENNReal.ofReal (‖F z‖^2))
    (fun t => ENNReal.ofReal (t^(p-3)))
    (((Lp.stronglyMeasurable F).measurable.norm.pow_const 2).ennreal_ofReal) hm
  have eq (t : ℝ) : {z | (t,z) ∈ s} = (highSet F t)ᶜ := by
    ext z; simp [s,highSet,not_le]
  simp_rw [eq] at h
  rw [h]
  apply lintegral_congr
  intro z
  let r := ‖F z‖
  have rn : 0 ≤ r := norm_nonneg _
  have eqs : {t | (t,z) ∈ s} ∩ Ioi 0 = Ioi r := by
    change Ioi r ∩ Ioi 0 = Ioi r
    exact inter_eq_left.mpr (Ioi_subset_Ioi rn)
  rw [eqs]
  change ENNReal.ofReal (r^2) * (∫⁻ t in Ioi r, ENNReal.ofReal (t^(p-3))) =
    ENNReal.ofReal (r^p/(2-p))
  by_cases hr : r = 0
  · simp [hr,Real.zero_rpow (by linarith : p ≠ 0)]
  · have rp := lt_of_le_of_ne rn (Ne.symm hr)
    rw [power_lintegral_Ioi (by linarith : p-3 < -1) rp,← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    rw [show p-3+1=p-2 by ring,← mul_div_assoc,mul_neg,neg_div,
      ← Real.rpow_natCast r 2,← Real.rpow_add rp]
    norm_num
    rw [show p-2 = -(2-p) by ring,div_neg,neg_neg]

theorem high_tail_integral (F : PlaneLp 2) {p : ℝ} (hp : 1 < p) (hp' : p < 2) :
    (∫⁻ t in Ioi 0, (∫⁻ z in highSet F t, ENNReal.ofReal ‖F z‖) *
        ENNReal.ofReal (t^(p-2))) =
      ∫⁻ z, ENNReal.ofReal (‖F z‖^p/(p-1)) := by
  let s : Set (ℝ × ℂ) := {x | x.1 ≤ ‖F x.2‖}
  have hs : MeasurableSet s := measurableSet_le measurable_fst
    ((Lp.stronglyMeasurable F).measurable.norm.comp measurable_snd)
  have h := tail_weight_swap s hs (fun z => ENNReal.ofReal ‖F z‖)
    (fun t => ENNReal.ofReal (t^(p-2))) (Lp.stronglyMeasurable F).measurable.norm.ennreal_ofReal
    (by fun_prop)
  have eq (t : ℝ) : {z | (t,z) ∈ s} = highSet F t := rfl
  simp_rw [eq] at h
  rw [h]
  apply lintegral_congr
  intro z
  let r := ‖F z‖
  have rn : 0 ≤ r := norm_nonneg _
  have eqs : {t | (t,z) ∈ s} ∩ Ioi 0 = Ioc 0 r := by
    ext t; simp [s,r,and_comm]
  rw [eqs,power_lintegral_Ioc (by linarith : -1 < p-2) rn,← ENNReal.ofReal_mul rn]
  change ENNReal.ofReal (r*(r^(p-2+1)/(p-2+1))) = ENNReal.ofReal (r^p/(p-1))
  congr 1
  by_cases hr : r = 0
  · simp [hr,Real.zero_rpow (by linarith : p ≠ 0)]
  · have rp := lt_of_le_of_ne rn (Ne.symm hr)
    rw [show p-2+1=p-1 by ring,← mul_div_assoc,
      show r*r^(p-1)=r^p by
        calc
          _ = r^(1:ℝ)*r^(p-1) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add rp,show 1+(p-1)=p by ring]]

end Quasiconformal.AhlforsBers
end
