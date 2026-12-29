/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.CauchyLp
public import Foundations.Quasiconformal.AhlforsBers.Variation
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section
/-! # Compactly supported coefficient step of Ahlfors–Bers §§2, 5

Localizing an L∞ coefficient to a disk gives an Lᵖ forcing term.
Using the operator solution and truncated Cauchy evaluations we
construct an analytic principal-solution candidate and its
three-point normalization. The reconstruction theorem identifying
it with the actual MRMT solution is not assumed implicitly. -/
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers
open Metric Teichmuller.Gardiner

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

def diskIndicator (R : ℝ) : PlaneLp p :=
  indicatorConstLp p (s := ball (0:ℂ) R) measurableSet_ball (measure_ball_lt_top (μ := (volume : Measure ℂ))).ne (1:ℂ)

omit [Fact (1 ≤ p)] in
theorem diskIndicator_ae (R : ℝ) :
    diskIndicator p R =ᵐ[volume] (ball (0:ℂ) R).indicator (fun _ => (1:ℂ)) :=
  indicatorConstLp_coeFn

/-- A continuous linear map from the entire L∞ coefficient space into Lᵖ. -/
def diskForcing (R : ℝ) : Coeff →L[ℂ] PlaneLp p :=
  (multiplication p).flip (diskIndicator p R)

theorem diskForcing_ae (R : ℝ) (μ : Coeff) :
    diskForcing p R μ =ᵐ[volume] (ball (0:ℂ) R).indicator (fun z => μ z) := by
  filter_upwards [multiplication_ae p μ (diskIndicator p R),diskIndicator_ae p R] with z e h
  change multiplication p μ (diskIndicator p R) z = _
  rw [e,h]
  by_cases hz : z ∈ ball (0:ℂ) R <;> simp [hz]

def diskCoeff (R : ℝ) : Coeff →L[ℂ] Coeff := diskForcing ⊤ R

theorem diskCoeff_norm (R : ℝ) (μ : Coeff) : ‖diskCoeff R μ‖ ≤ ‖μ‖ := by
  have hb : ‖diskIndicator ⊤ R‖ ≤ 1 := by
    apply Lp.norm_le_of_ae_bound_top zero_le_one
    filter_upwards [diskIndicator_ae ⊤ R] with z e
    rw [e]
    by_cases hz : z ∈ ball (0:ℂ) R <;> simp [hz]
  calc
    ‖diskCoeff R μ‖ = ‖multiplication ⊤ μ (diskIndicator ⊤ R)‖ := rfl
    _ ≤ ‖multiplication ⊤ μ‖ * ‖diskIndicator ⊤ R‖ :=
      (multiplication ⊤ μ).le_opNorm _
    _ ≤ ‖μ‖ * 1 := mul_le_mul (multiplication_norm ⊤ μ) hb
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_one _

variable {p}
variable (T : PlaneLp p →L[ℂ] PlaneLp p)

def localizedDensity (R : ℝ) (μ : Coeff) : PlaneLp p :=
  density T (diskCoeff R μ) (diskForcing p R μ)

theorem localizedDensity_analytic (R : ℝ) (μ : Coeff) (small : ‖μ‖ * ‖T‖ < 1) :
    AnalyticAt ℂ (localizedDensity T R) μ := by
  have hs := (mul_le_mul_of_nonneg_right (diskCoeff_norm R μ) (norm_nonneg T)).trans_lt small
  exact AnalyticAt.comp (f := fun ν : Coeff => (diskCoeff R ν,diskForcing p R ν))
    (g := fun x : Coeff × PlaneLp p => density T x.1 x.2)
    (density_analytic T (diskCoeff R μ) (diskForcing p R μ) hs)
    (((diskCoeff R).analyticAt μ).prod ((diskForcing p R).analyticAt μ))

theorem localizedDensity_zero (R : ℝ) : localizedDensity T R 0 = 0 := by
  simp [localizedDensity,density_zero]

theorem localizedDensity_derivative_zero (R : ℝ) :
    HasFDerivAt (localizedDensity T R) (diskForcing p R) 0 := by
  have b : DifferentiableAt ℂ (fun μ => resolvent T (diskCoeff R μ)) 0 :=
    ((resolvent_analytic T (diskCoeff R 0) (by simp)).differentiableAt).comp 0
      (diskCoeff R).differentiableAt
  have d := b.hasFDerivAt.clm_apply (diskForcing p R).hasFDerivAt
  apply d.congr_fderiv
  apply ContinuousLinearMap.ext
  intro η
  simp [resolvent_zero]

/-- The Lᵖ fixed point is supported on the same disk as the coefficient. -/
theorem localizedDensity_support (R : ℝ) (μ : Coeff) (small : ‖μ‖ * ‖T‖ < 1) :
    ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → localizedDensity T R μ z = 0 := by
  have hs := (mul_le_mul_of_nonneg_right (diskCoeff_norm R μ) (norm_nonneg T)).trans_lt small
  have eq := density_equation T (diskCoeff R μ) (diskForcing p R μ) hs
  change localizedDensity T R μ = multiplication p (diskCoeff R μ) (T (localizedDensity T R μ)) +
    diskForcing p R μ at eq
  have e : ((localizedDensity T R μ) : ℂ → ℂ) =ᵐ[volume]
      fun z => multiplication p (diskCoeff R μ) (T (localizedDensity T R μ)) z + diskForcing p R μ z := by
    have ee : ((localizedDensity T R μ) : ℂ → ℂ) =ᵐ[volume]
        ((multiplication p (diskCoeff R μ) (T (localizedDensity T R μ)) + diskForcing p R μ : PlaneLp p) : ℂ → ℂ) :=
      Eventually.of_forall (congrFun (congrArg (fun h : PlaneLp p => (h : ℂ → ℂ)) eq))
    exact ee.trans ((Lp.coeFn_add _ _).trans (Eventually.of_forall fun _ => rfl))
  filter_upwards [e,multiplication_ae p (diskCoeff R μ) (T (localizedDensity T R μ)),
    diskForcing_ae ⊤ R μ,diskForcing_ae p R μ] with z hz e a b hn
  rw [hz,e,show diskCoeff R μ z = _ from a,b]
  simp [hn]

variable {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
  [ENNReal.HolderConjugate (ENNReal.ofReal q) p]

/-- Absolute Cauchy kernel on a bounded disk, extended by zero. -/
def diskKernel (R : ℝ) (w : ℂ) : ℂ → ℂ :=
  (ball (0:ℂ) R).indicator (fun z => (z-w)⁻¹)

omit [Fact (1 ≤ ENNReal.ofReal q)] in
theorem diskKernel_memLp (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) :
    MemLp (diskKernel R w) (ENNReal.ofReal q) (volume : Measure ℂ) :=
  (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
    (cauchy_local_memLp w R q (zero_lt_one.trans_le hq) q2)

/-- Principal Cauchy integral at w on densities supported on the disk. -/
def principalEval (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) :
    PlaneLp p →L[ℂ] ℂ :=
  (-(1/(Real.pi:ℂ))) •
    ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume (ENNReal.ofReal q) p
      ((diskKernel_memLp R w hq q2).toLp (diskKernel R w)))

theorem principalEval_apply (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) (h : PlaneLp p) :
    principalEval R w hq q2 h =
      -(1/(Real.pi:ℂ)) * ∫ z : ℂ, h z * diskKernel R w z := by
  unfold principalEval
  rw [smul_apply,smul_eq_mul,ContinuousLinearMap.lpPairing_eq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [(diskKernel_memLp R w hq q2).coeFn_toLp] with z e
  rw [ContinuousLinearMap.mul_apply',e,mul_comm]

def principalCandidate (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) (μ : Coeff) : ℂ :=
  w + principalEval R w hq q2 (localizedDensity T R μ)

theorem principalCandidate_analytic (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2)
    (μ : Coeff) (small : ‖μ‖ * ‖T‖ < 1) :
    AnalyticAt ℂ (principalCandidate T R w hq q2) μ :=
  analyticAt_const.add (AnalyticAt.comp (g := principalEval R w hq q2)
    ((principalEval R w hq q2).analyticAt _) (localizedDensity_analytic T R μ small))

theorem principalCandidate_zero (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) :
    principalCandidate T R w hq q2 0 = w := by
  simp [principalCandidate,localizedDensity_zero]

/-- At zero the derivative of the principal candidate is just the
Cauchy transform of the (localized) coefficient direction. -/
def principalDerivative (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) : Coeff →L[ℂ] ℂ :=
  (principalEval R w hq q2).comp (diskForcing p R)

theorem principalCandidate_derivative_zero (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) :
    HasFDerivAt (principalCandidate T R w hq q2) (principalDerivative (p := p) R w hq q2) 0 :=
  ((principalEval R w hq q2).hasFDerivAt.comp 0 (localizedDensity_derivative_zero T R)).const_add w

def normalizedCandidate (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) (μ : Coeff) : ℂ :=
  (principalCandidate T R w hq q2 μ - principalCandidate T R 0 hq q2 μ) /
    (principalCandidate T R 1 hq q2 μ - principalCandidate T R 0 hq q2 μ)

theorem normalizedCandidate_analytic (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2)
    (μ : Coeff) (small : ‖μ‖ * ‖T‖ < 1)
    (distinct : principalCandidate T R 1 hq q2 μ ≠ principalCandidate T R 0 hq q2 μ) :
    AnalyticAt ℂ (normalizedCandidate T R w hq q2) μ :=
  ((principalCandidate_analytic T R w hq q2 μ small).sub
    (principalCandidate_analytic T R 0 hq q2 μ small)).div
    ((principalCandidate_analytic T R 1 hq q2 μ small).sub
      (principalCandidate_analytic T R 0 hq q2 μ small)) (sub_ne_zero.mpr distinct)

theorem normalizedCandidate_analytic_zero (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) :
    AnalyticAt ℂ (normalizedCandidate T R w hq q2) 0 :=
  normalizedCandidate_analytic T R w hq q2 0 (by simp)
    (by simp [principalCandidate_zero])

/-- The quotient normalization contributes the affine correction to
the first variation. -/
def normalizedDerivative (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) : Coeff →L[ℂ] ℂ :=
  principalDerivative (p := p) R w hq q2 - principalDerivative (p := p) R 0 hq q2 -
    w • (principalDerivative (p := p) R 1 hq q2 - principalDerivative (p := p) R 0 hq q2)

theorem normalizedCandidate_derivative_zero (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) :
    HasFDerivAt (normalizedCandidate T R w hq q2) (normalizedDerivative (p := p) R w hq q2) 0 := by
  let f := fun μ : Coeff => principalCandidate T R w hq q2 μ - principalCandidate T R 0 hq q2 μ
  let g := fun μ : Coeff => principalCandidate T R 1 hq q2 μ - principalCandidate T R 0 hq q2 μ
  have hf := (principalCandidate_derivative_zero T R w hq q2).sub
    (principalCandidate_derivative_zero T R 0 hq q2)
  have hg := (principalCandidate_derivative_zero T R 1 hq q2).sub
    (principalCandidate_derivative_zero T R 0 hq q2)
  have f0 : f 0 = w := by simp [f,principalCandidate_zero]
  have g0 : g 0 = 1 := by simp [g,principalCandidate_zero]
  have hi := (hasFDerivAt_inv' (𝕜 := ℂ) (x := g 0) (by rw [g0]; exact one_ne_zero)).comp 0 hg
  have hm := hf.mul hi
  apply hm.congr_fderiv
  apply ContinuousLinearMap.ext
  intro η
  change f 0 • (-(mulLeftRight ℂ ℂ (g 0)⁻¹ (g 0)⁻¹))
    ((principalDerivative (p := p) R 1 hq q2 - principalDerivative (p := p) R 0 hq q2) η) +
    (g 0)⁻¹ • ((principalDerivative (p := p) R w hq q2 - principalDerivative (p := p) R 0 hq q2) η) = _
  rw [g0,f0]
  simp [normalizedDerivative,ContinuousLinearMap.mulLeftRight_apply,smul_eq_mul]
  ring

end Quasiconformal.AhlforsBers
end
