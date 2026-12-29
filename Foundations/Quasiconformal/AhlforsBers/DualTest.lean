/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.BeurlingDuality

@[expose] public section
/-! # Truncated norming tests above exponent two
These tests recover the p-norm of an arbitrary L² vector without
assuming that it already lies in Lᵖ. -/
open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers

def dualCut (H : PlaneLp 2) (n : ℕ) : Set ℂ := {z | ‖H z‖ ≤ n}

theorem dualCut_measurable (H : PlaneLp 2) (n : ℕ) : MeasurableSet (dualCut H n) :=
  measurableSet_le (Lp.stronglyMeasurable H).measurable.norm measurable_const

def dualTestFun (H : PlaneLp 2) (p : ℝ) (n : ℕ) : ℂ → ℂ :=
  (dualCut H n).indicator (fun z => conj (H z) * (‖H z‖^(p-2):ℝ))

theorem dualTestFun_measurable (H : PlaneLp 2) (p : ℝ) (n : ℕ) :
    Measurable (dualTestFun H p n) := by
  apply Measurable.indicator _ (dualCut_measurable H n)
  exact (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable H).measurable).mul
    (Complex.continuous_ofReal.measurable.comp (by fun_prop))

theorem dualTestFun_norm_bound (H : PlaneLp 2) {p : ℝ} (hp : 2 < p) (n : ℕ) (z : ℂ) :
    ‖dualTestFun H p n z‖ ≤ (n:ℝ)^(p-2)*‖H z‖ := by
  by_cases h : z ∈ dualCut H n
  · rw [dualTestFun,indicator_of_mem h,norm_mul,Complex.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) h (by linarith)) (norm_nonneg _)
  · rw [dualTestFun,indicator_of_notMem h,norm_zero]
    positivity

theorem dualTestFun_memLp2 (H : PlaneLp 2) {p : ℝ} (hp : 2 < p) (n : ℕ) :
    MemLp (dualTestFun H p n) 2 volume := by
  have h := (Lp.memLp H).norm.const_smul ((n:ℝ)^(p-2))
  refine h.of_le (dualTestFun_measurable H p n).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  change ‖dualTestFun H p n z‖ ≤ ‖(n:ℝ)^(p-2) * ‖H z‖‖
  rw [Real.norm_of_nonneg (by positivity)]
  exact dualTestFun_norm_bound H hp n z

def dualTest (H : PlaneLp 2) {p : ℝ} (hp : 2 < p) (n : ℕ) : PlaneLp 2 :=
  (dualTestFun_memLp2 H hp n).toLp (dualTestFun H p n)

theorem dualTest_ae (H : PlaneLp 2) {p : ℝ} (hp : 2 < p) (n : ℕ) :
    (⇑(dualTest H hp n)) =ᵐ[volume] dualTestFun H p n :=
  MemLp.coeFn_toLp _

theorem dualTestFun_norm_power (H : PlaneLp 2) {p q : ℝ}
    (hp : 2 < p) (hq : 1 < q) (hpq : (p-1)*q = p) (n : ℕ) (z : ℂ) :
    ‖dualTestFun H p n z‖^q = (dualCut H n).indicator (fun z => ‖H z‖^p) z := by
  by_cases h : z ∈ dualCut H n
  · rw [dualTestFun,indicator_of_mem h,indicator_of_mem h,norm_mul,Complex.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hz : ‖H z‖ = 0
    · simp [hz,Real.zero_rpow (by linarith : p ≠ 0),Real.zero_rpow (by linarith : q ≠ 0)]
    · have pos := lt_of_le_of_ne (norm_nonneg (H z)) (Ne.symm hz)
      have e : ‖H z‖*‖H z‖^(p-2) = ‖H z‖^(p-1) := by
        calc
          _ = ‖H z‖^(1:ℝ)*‖H z‖^(p-2) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add pos,show 1+(p-2)=p-1 by ring]
      rw [e,← Real.rpow_mul pos.le,hpq]
  · rw [dualTestFun,indicator_of_notMem h,indicator_of_notMem h,norm_zero,Real.zero_rpow (by linarith : q≠0)]

theorem dualTestFun_pair (H : PlaneLp 2) {p : ℝ} (hp : 2 < p) (n : ℕ) (z : ℂ) :
    H z * dualTestFun H p n z =
      ((dualCut H n).indicator (fun z => ‖H z‖^p) z : ℝ) := by
  by_cases h : z ∈ dualCut H n
  · rw [dualTestFun,indicator_of_mem h,indicator_of_mem h,← mul_assoc,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,← Complex.ofReal_mul]
    congr 1
    by_cases hz : ‖H z‖ = 0
    · simp [hz,Real.zero_rpow (by linarith : p ≠ 0)]
    · have pos := lt_of_le_of_ne (norm_nonneg (H z)) (Ne.symm hz)
      rw [← Real.rpow_natCast _ 2,← Real.rpow_add pos]
      norm_num
  · rw [dualTestFun,indicator_of_notMem h,indicator_of_notMem h,mul_zero,Complex.ofReal_zero]

def dualMoment (H : PlaneLp 2) (p : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ z in dualCut H n, ‖H z‖ₑ^p

theorem dualMoment_integrable (H : PlaneLp 2) {p : ℝ} (hp : 2 < p) (n : ℕ) :
    IntegrableOn (fun z => ‖H z‖^p) (dualCut H n) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp H).aestronglyMeasurable).mp (Lp.memLp H)
  have h := (hi.const_mul ((n:ℝ)^(p-2))).integrableOn (s := dualCut H n)
  apply h.mono' ((Lp.stronglyMeasurable H).measurable.norm.pow_const p).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (dualCut_measurable H n)] with z hz
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  by_cases h0 : ‖H z‖ = 0
  · simp [h0,Real.zero_rpow (by linarith : p ≠ 0)]
  · have pos := lt_of_le_of_ne (norm_nonneg (H z)) (Ne.symm h0)
    calc
      _ = ‖H z‖^(p-2) * ‖H z‖^(2:ℝ) := by rw [← Real.rpow_add pos,show p-2+2=p by ring]
      _ ≤ (n:ℝ)^(p-2)*‖H z‖^2 := by
        rw [Real.rpow_two]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hz (by linarith)) (sq_nonneg _)

theorem dualMoment_eq (H : PlaneLp 2) {p : ℝ} (hp : 2 < p) (n : ℕ) :
    dualMoment H p n = ENNReal.ofReal (∫ z in dualCut H n, ‖H z‖^p) := by
  rw [dualMoment,ofReal_integral_eq_lintegral_ofReal (dualMoment_integrable H hp n)
    (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  simp_rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ p)]

theorem dualMoment_finite (H : PlaneLp 2) {p : ℝ} (hp : 2 < p) (n : ℕ) :
    dualMoment H p n ≠ ∞ := by rw [dualMoment_eq H hp n]; exact ENNReal.ofReal_ne_top

theorem dualTest_moment (H : PlaneLp 2) {p q : ℝ} (hp : 2 < p) (hq : 1 < q)
    (hpq : (p-1)*q = p) (n : ℕ) :
    (∫⁻ z, ‖dualTest H hp n z‖ₑ^q) = dualMoment H p n := by
  rw [lintegral_congr_ae ((dualTest_ae H hp n).mono fun z h => by rw [h])]
  simp_rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ q),
    dualTestFun_norm_power H hp hq hpq n]
  have e (z : ℂ) : ENNReal.ofReal ((dualCut H n).indicator (fun z => ‖H z‖^p) z) =
      (dualCut H n).indicator (fun z => ‖H z‖ₑ^p) z := by
    by_cases h : z ∈ dualCut H n <;>
      simp [h,← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ p)]
  simp_rw [e,lintegral_indicator (dualCut_measurable H n),dualMoment]

theorem dualTest_memLp (H : PlaneLp 2) {p q : ℝ} (hp : 2 < p) (hq : 1 < q)
    (hpq : (p-1)*q = p) (n : ℕ) :
    MemLp (dualTest H hp n) (ENNReal.ofReal q) volume := by
  have qp : 0 < q := by linarith
  apply (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr qp)
    ENNReal.ofReal_ne_top (Lp.stronglyMeasurable (dualTest H hp n)).aestronglyMeasurable).mpr
  rw [ENNReal.toReal_ofReal qp.le,dualTest_moment H hp hq hpq]
  exact (dualMoment_finite H hp n).lt_top

theorem dualTest_eLpNorm (H : PlaneLp 2) {p q : ℝ} (hp : 2 < p) (hq : 1 < q)
    (hpq : (p-1)*q = p) (n : ℕ) :
    eLpNorm (dualTest H hp n) (ENNReal.ofReal q) volume = (dualMoment H p n)^(1/q) := by
  have qp : 0 < q := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr qp)
    ENNReal.ofReal_ne_top (Lp.stronglyMeasurable (dualTest H hp n)).aestronglyMeasurable,
    ENNReal.toReal_ofReal qp.le,dualTest_moment H hp hq hpq]

theorem dualTest_pair_moment (H : PlaneLp 2) {p : ℝ} (hp : 2 < p) (n : ℕ) :
    ENNReal.ofReal ‖bilinearL2 H (dualTest H hp n)‖ = dualMoment H p n := by
  rw [bilinearL2_integral,dualMoment_eq H hp n]
  have e : (∫ z, H z * dualTest H hp n z) =
      ∫ z, (((dualCut H n).indicator (fun z => ‖H z‖^p) z : ℝ) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [dualTest_ae H hp n] with z hz
    rw [hz,dualTestFun_pair H hp]
  rw [e,integral_complex_ofReal,Complex.norm_real,integral_indicator (dualCut_measurable H n),
    Real.norm_of_nonneg (setIntegral_nonneg (dualCut_measurable H n) fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]

theorem dualMoment_iSup (H : PlaneLp 2) {p : ℝ} (_hp : 2 < p) :
    (∫⁻ z, ‖H z‖ₑ^p) = ⨆ n : ℕ, dualMoment H p n := by
  let f (n : ℕ) := (dualCut H n).indicator (fun z => ‖H z‖ₑ^p)
  have fm (n : ℕ) : Measurable (f n) := ((Lp.stronglyMeasurable H).measurable.eNorm.pow_const p).indicator
    (dualCut_measurable H n)
  have mono : Monotone f := by
    intro i j hij z
    by_cases h : z ∈ dualCut H i
    · have h' : z ∈ dualCut H j := (show ‖H z‖ ≤ (i:ℝ) from h).trans (by exact_mod_cast hij)
      simp [f,h,h']
    · simp [f,h]
  have eq (z : ℂ) : (⨆ n, f n z) = ‖H z‖ₑ^p := by
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases h : z ∈ dualCut H n <;> simp [f,h]
    · obtain ⟨n,hn⟩ := exists_nat_ge ‖H z‖
      exact le_iSup_of_le n (by simp [f,show z ∈ dualCut H n from hn])
  simp_rw [← eq,lintegral_iSup fm mono]
  simp_rw [f,lintegral_indicator (dualCut_measurable H _),dualMoment]

end Quasiconformal.AhlforsBers
end
