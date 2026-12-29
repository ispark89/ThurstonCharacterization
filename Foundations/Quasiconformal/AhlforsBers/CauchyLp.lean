/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.Operator
public import Foundations.TeichmullerSpaces.Gardiner.NormalizedKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

@[expose] public section
/-! # Lᵖ Cauchy evaluation for 0,1,∞ normalization

The kernel has simple poles and cubic decay. The existing
quadratic-differential partial fractions and radial integration
are used to upgrade its L¹ integrability to Lᵠ, 1 ≤ q < 2.
Consequently normalized Cauchy evaluation is a continuous linear
functional on Lᵖ for the conjugate exponent p. -/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped ENNReal Thurston.Sphere OnePoint
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.SphereQuadratic Teichmuller.Gardiner Metric

private theorem inv_local_rpow (w : ℂ) (R q : ℝ) (q2 : q < 2) :
    IntegrableOn (fun z : ℂ => ‖(z-w)⁻¹‖ ^ q) (ball 0 R) := by
  have hz : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-q)) (ball 0 (R + ‖w‖)) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := q) (by rw [Complex.finrank_real_complex]; norm_num) ?_ ?_ ?_
    · simpa [Complex.finrank_real_complex] using q2
    · exact Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul]
    · exact (by fun_prop : Measurable (fun z : ℂ => ‖z‖ ^ (-q))).aestronglyMeasurable
  have h := ((integrable_indicator_iff measurableSet_ball).mpr hz).comp_sub_right w
  refine h.integrableOn.congr_fun ?_ measurableSet_ball
  intro z hz'
  have sub : z - w ∈ ball 0 (R + ‖w‖) := by
    rw [mem_ball_zero_iff] at hz' ⊢
    exact (norm_sub_le _ _).trans_lt (by linarith)
  change (ball 0 (R + ‖w‖)).indicator (fun z : ℂ => ‖z‖ ^ (-q)) (z-w) = _
  rw [indicator_of_mem sub]
  change ‖z-w‖ ^ (-q) = ‖(z-w)⁻¹‖ ^ q
  rw [norm_inv,Real.rpow_neg (norm_nonneg _),Real.inv_rpow (norm_nonneg _)]

theorem cauchy_local_memLp (w : ℂ) (R q : ℝ) (hq : 0 < q) (q2 : q < 2) :
    MemLp (fun z : ℂ => (z-w)⁻¹) (ENNReal.ofReal q) (volume.restrict (ball 0 R)) := by
  apply (integrable_norm_rpow_iff (by fun_prop) (by simp [hq]) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hq.le]
  exact inv_local_rpow w R q q2

/-- Terms in the cancelled partial fraction expansion belong to Lᵠ
on the tail for every q ≥ 1. -/
theorem cauchy_tail_memLp (w a : ℂ) (R q : ℝ) (hr : 1 < R) (hw : 2*‖w‖ ≤ R)
    (hq : 1 ≤ q) :
    MemLp (fun z : ℂ => a / (z^2 * (z-w))) (ENNReal.ofReal q)
      (volume.restrict (ball 0 R)ᶜ) := by
  have qp : 0 < q := zero_lt_one.trans_le hq
  apply (integrable_norm_rpow_iff (by apply Measurable.aestronglyMeasurable; fun_prop) (by simp [qp]) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal qp.le]
  apply ((cubic_tail R hr).const_mul ((2*‖a‖)^q)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
  have u : R ≤ ‖z‖ := by simpa only [mem_compl_iff,mem_ball_zero_iff,not_lt] using hz
  have v : 0 < ‖z‖ := by linarith
  have wle : ‖z‖ ≤ 2 * ‖z-w‖ := by linarith [norm_sub_norm_le z w]
  have v' : 0 < ‖z-w‖ := by linarith
  have bd : ‖a / (z^2*(z-w))‖ ≤ (2*‖a‖)*(‖z‖^3)⁻¹ := by
    simp only [norm_div,norm_mul,norm_pow,← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = ‖a‖ * ‖z‖^2 * ‖z‖ := by ring
      _ ≤ ‖a‖ * ‖z‖^2 * (2 * ‖z-w‖) := by gcongr
      _ = _ := by ring
  have small : (‖z‖^3)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact one_le_pow₀ (by linarith : 1 ≤ ‖z‖)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    _ ≤ ((2*‖a‖)*(‖z‖^3)⁻¹)^q := Real.rpow_le_rpow (norm_nonneg _) bd qp.le
    _ = (2*‖a‖)^q * ((‖z‖^3)⁻¹)^q := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (2*‖a‖)^q * (‖z‖^3)⁻¹ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one (by positivity) small hq)
        (by positivity)

/-- Generalize the existing simple-pole integrability theorem to q < 2. -/
theorem quadratic_memLp {P : Set Y} (hp : P.Finite) (d : Q P) {q : ℝ} (hq : 1 ≤ q)
    (q2 : q < 2) : MemLp (coeff d) (ENNReal.ofReal q) (volume : Measure ℂ) := by
  classical
  obtain ⟨B,hB⟩ := ((nodes hp).image (fun w => 2*‖w‖)).exists_le
  let R := 2 + |B|
  have hr : 1 < R := by unfold R; linarith [abs_nonneg B]
  have hw (w) (h : w ∈ nodes hp) : 2*‖w‖ ≤ R := by
    have b : 2*‖w‖ ≤ B := hB _ (Finset.mem_image_of_mem _ h)
    unfold R
    linarith [le_abs_self B]
  have avoids : ∀ᵐ z : ℂ, z ∉ nodes hp := by
    rw [ae_iff]
    simpa using (nodes hp).finite_toSet.measure_zero volume
  have localMem : MemLp (coeff d) (ENNReal.ofReal q) (volume.restrict (ball 0 R)) := by
    have each (w : ℂ) (_ : w ∈ nodes hp) :
        MemLp (fun z : ℂ => principal d w / (z-w)) (ENNReal.ofReal q)
          (volume.restrict (ball 0 R)) := by
      simpa only [div_eq_mul_inv] using
        (cauchy_local_memLp w R q (zero_lt_one.trans_le hq) q2).const_mul (principal d w)
    refine MemLp.ae_eq ?_ (memLp_finsetSum (nodes hp) each)
    filter_upwards [ae_restrict_of_ae avoids] with z hz using (partial_fractions hp d hz).symm
  have tailMem : MemLp (coeff d) (ENNReal.ofReal q) (volume.restrict (ball 0 R)ᶜ) := by
    have each (w : ℂ) (h : w ∈ nodes hp) := cauchy_tail_memLp w (principal d w * w^2) R q hr (hw w h) hq
    refine MemLp.ae_eq ?_ (memLp_finsetSum (nodes hp) each)
    filter_upwards [ae_restrict_of_ae avoids,ae_restrict_mem measurableSet_ball.compl] with z hz hn
    have nz : z ≠ 0 := by
      rintro rfl
      exact hn (Metric.mem_ball_self (by linarith))
    exact (expanded_at_infty hp d hz nz).symm
  rw [← Measure.restrict_add_restrict_compl (μ := (volume : Measure ℂ)) (s := ball (0:ℂ) R) measurableSet_ball]
  exact localMem.add_measure tailMem

theorem normalizedKernel_memLp (w : ℂ) {q : ℝ} (hq : 1 ≤ q) (q2 : q < 2) :
    MemLp (normalizedKernel w) (ENNReal.ofReal q) (volume : Measure ℂ) := by
  by_cases w0 : w = 0
  · rw [show normalizedKernel w = (0 : ℂ → ℂ) by ext z; simp [w0,normalizedKernel]]
    exact MemLp.zero
  by_cases w1 : w = 1
  · rw [show normalizedKernel w = (0 : ℂ → ℂ) by ext z; simp [w1,normalizedKernel]]
    exact MemLp.zero
  let P : Set Y := {(OnePoint.infty : Y), ((0:ℂ):Y), ((1:ℂ):Y), (w:Y)}
  have hp : P.Finite := by simp [P]
  have hi : (OnePoint.infty : Y) ∈ P := by simp [P]
  have h0 : (0:ℂ) ∈ nodes hp := (mem_nodes hp _).mpr (by simp [P])
  have h1 : (1:ℂ) ∈ nodes hp := (mem_nodes hp _).mpr (by simp [P])
  have hw : w ∈ nodes hp := (mem_nodes hp _).mpr (by simp [P])
  exact MemLp.ae_eq (kernel_coeff hp hi h0 h1 hw w0 w1)
    (quadratic_memLp hp (kernelDifferential hp hi h0 h1 hw w0 w1) hq q2)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
  [ENNReal.HolderConjugate (ENNReal.ofReal q) p]

/-- Evaluation of the normalized Cauchy transform at a fixed w, as a
bounded complex-linear functional of a density in Lᵖ. -/
def cauchyEval (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) : PlaneLp p →L[ℂ] ℂ :=
  (-(1/(Real.pi:ℂ))) •
    ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume (ENNReal.ofReal q) p
      ((normalizedKernel_memLp w hq q2).toLp (normalizedKernel w)))

theorem cauchyEval_apply (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) (h : PlaneLp p) :
    cauchyEval w hq q2 h =
      -(1/(Real.pi:ℂ)) * ∫ z : ℂ, h z * normalizedKernel w z := by
  unfold cauchyEval
  rw [smul_apply,smul_eq_mul,ContinuousLinearMap.lpPairing_eq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [(normalizedKernel_memLp w hq q2).coeFn_toLp] with z e
  rw [ContinuousLinearMap.mul_apply',e,mul_comm]

end Quasiconformal.AhlforsBers
end
