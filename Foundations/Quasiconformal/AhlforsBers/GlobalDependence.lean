/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.AEConvergenceSphere
public import Foundations.Quasiconformal.AhlforsBers.AnalyticLimit

@[expose] public section
/-! # Ahlfors–Bers holomorphic dependence, with no support restriction -/
open MeasureTheory Set Filter Topology Metric Surface Thurston Thurston.Sphere
open scoped OnePoint Manifold ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Beltrami

/-- Evaluation of the genuine normalized MRMT solution in the affine plane. -/
def actualSolution (μ : Coeff) (w : ℂ) : ℂ := affine (solutionMap μ).val w

theorem actualLocalized_tendsto (μ : Coeff) (small : ‖μ‖ < 1) (w : ℂ) :
    Tendsto (fun n : ℕ => actualLocalized n μ w) atTop (𝓝 (actualSolution μ w)) := by
  let ν : Disk := ⟨μ,mem_ball_zero_iff.mpr small⟩
  let k := (1+‖μ‖)/2
  have kp : 0 < k := by dsimp [k]; positivity
  have kl : k < 1 := by dsimp [k]; linarith
  have hk : ‖ν.val‖ ≤ k := by change ‖μ‖ ≤ k; dsimp [k]; linarith
  have h := cutoff_solution_tendsto ν kp kl hk
  exact ((continuous_id (X := C(ℂ,ℂ))).eval_const w).continuousAt.tendsto.comp h

/-- Uniform local boundedness in the parameter, independent of the cutoff. -/
theorem actualLocalized_uniform_bound {k : ℝ} (kp : 0 < k) (kl : k < 1) (w : ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (R : ℝ) (μ : Coeff), ‖μ‖ ≤ k → ‖actualLocalized R μ w‖ ≤ M := by
  have hc := motionClosure_compact kp.le kl
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (((continuous_id (X := C(ℂ,ℂ))).eval_const w).continuousOn)
  refine ⟨max M 0,le_max_right _ _,fun R μ hμ => ?_⟩
  let ν : Disk := ⟨μ,mem_ball_zero_iff.mpr (hμ.trans_lt kl)⟩
  have h := hM _ (subset_closure (cutoff_mem_motionRange kp kl R ν hμ))
  exact h.trans (le_max_left _ _)

/-- The Ahlfors–Bers theorem in the complex Banach space of essentially
bounded Beltrami coefficients: evaluation of the normalized solution is
Fréchet analytic throughout the open unit ball, without a support condition. -/
theorem actualSolution_analytic (μ : Coeff) (small : ‖μ‖ < 1) (w : ℂ) :
    AnalyticAt ℂ (fun ν => actualSolution ν w) μ := by
  let k := (1+‖μ‖)/2
  let R := k-‖μ‖
  have kp : 0 < k := by dsimp [k]; positivity
  have kl : k < 1 := by dsimp [k]; linarith
  have rp : 0 < R := by dsimp [R,k]; linarith
  have sub (ν : Coeff) (hν : ν ∈ ball μ R) : ‖ν‖ ≤ k := by
    have e := norm_sub_norm_le ν μ
    have lt := mem_ball.mp hν
    rw [dist_eq_norm] at lt
    dsimp [R] at lt
    linarith
  obtain ⟨M,m0,hM⟩ := actualLocalized_uniform_bound kp kl w
  exact analyticAt_of_bounded_pointwise_limit (F := fun (n : ℕ) ν => actualLocalized n ν w)
    rp m0 (fun n ν hν => actualLocalized_analytic n w ν ((sub ν hν).trans_lt kl))
    (fun n ν hν => hM n ν (sub ν hν)) (fun ν hν => actualLocalized_tendsto ν ((sub ν hν).trans_lt kl) w)

theorem actualSolution_analyticOnNhd (w : ℂ) :
    AnalyticOnNhd ℂ (fun ν => actualSolution ν w) (ball (0:Coeff) 1) :=
  fun μ hμ => actualSolution_analytic μ (mem_ball_zero_iff.mp hμ) w

/-- Point evaluations of the sphere-valued normalized MRMT solution are
holomorphic in the Beltrami parameter (including at the point at infinity). -/
theorem normalizedSolution_mdifferentiable (y : Y) :
    MDifferentiableOn 𝓘(ℂ,Coeff) 𝓘(ℂ) (fun μ => (solutionMap μ).val y) (ball (0:Coeff) 1) := by
  intro μ hμ
  have near : ∀ᶠ ν in 𝓝 μ, ν ∈ ball (0:Coeff) 1 := isOpen_ball.eventually_mem hμ
  induction y using OnePoint.rec with
  | infty =>
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply mdifferentiableAt_const.congr_of_eventuallyEq
    filter_upwards [near] with ν hν
    exact (at_center ν hν).2.2.2
  | coe w =>
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply (Surface.Motion.dcoe (actualSolution_analytic μ (mem_ball_zero_iff.mp hμ) w).differentiableAt).congr_of_eventuallyEq
    filter_upwards [near] with ν hν
    have ne : (solutionMap ν).val (w:Y) ≠ (∞:Y) := by
      have h := finite_image (at_center ν hν).2.2.2 w
      rwa [south_source] at h
    exact (Surface.Motion.coe_south ne).symm


/-- Joint continuity of the normalized motion on the coefficient ball
and sphere, deduced from the previously formalized motion theorem. -/
theorem normalizedSolution_joint_continuous (μ : Coeff) (small : ‖μ‖ < 1) (y : Y) :
    ContinuousAt (fun p : Coeff × Y => (solutionMap p.1).val p.2) (μ,y) := by
  refine Surface.Motion.joint_sphere (a := fun ν : Coeff => (solutionMap ν).val) (z := μ) ?_ y
  filter_upwards [isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr small)] with ν hν
  intro z
  exact (normalizedSolution_mdifferentiable z ν hν).mdifferentiableAt (isOpen_ball.mem_nhds hν)


open Teichmuller.Gardiner

theorem actualSolution_fderiv_zero_apply (w : ℂ) (η : Coeff) :
    fderiv ℂ (fun ν => actualSolution ν w) 0 η = rayVelocity η w := by
  let k : ℝ := 1/2
  have kp : 0 < k := by norm_num [k]
  have kl : k < 1 := by norm_num [k]
  obtain ⟨M,m0,hM⟩ := actualLocalized_uniform_bound kp kl w
  have h (ν : Coeff) (hν : ν ∈ ball (0:Coeff) k) : ‖ν‖ < k := mem_ball_zero_iff.mp hν
  have lim := fderiv_apply_tendsto_of_bounded_pointwise_limit
    (F := fun (n : ℕ) ν => actualLocalized n ν w) (g := fun ν => actualSolution ν w)
    (c := (0:Coeff)) kp m0
    (fun n ν hν => actualLocalized_analytic n w ν ((h ν hν).trans kl))
    (fun n ν hν => hM n ν (h ν hν).le)
    (fun ν hν => actualLocalized_tendsto ν ((h ν hν).trans kl) w) η
  have lim' : Tendsto (fun n : ℕ => rayVelocity (diskCoeff n η) w) atTop
      (𝓝 (fderiv ℂ (fun ν => actualSolution ν w) 0 η)) :=
    lim.congr' (Eventually.of_forall fun n => actualLocalized_fderiv_zero_apply n w η)
  have li := tendsto_integral_of_dominated_convergence
    (fun z : ℂ => ‖η z * Teichmuller.Gardiner.normalizedKernel w z‖)
    (fun n : ℕ => (normalizedKernel_integrable_all (diskCoeff n η) w).aestronglyMeasurable)
    (normalizedKernel_integrable_all η w).norm (fun n => by
      filter_upwards [diskForcing_ae ⊤ n η] with z e
      change ‖diskForcing ⊤ n η z * Teichmuller.Gardiner.normalizedKernel w z‖ ≤ _
      rw [e]
      by_cases hz : z ∈ ball (0:ℂ) (n:ℝ) <;> simp [hz]; positivity)
    (f := fun z : ℂ => η z * Teichmuller.Gardiner.normalizedKernel w z) (by
      filter_upwards [diskCoeff_tendsto_ae η] with z hz
      exact hz.mul_const _)
  exact tendsto_nhds_unique lim' (li.const_mul (-(1/(Real.pi:ℂ))))

/-- The normalized first variation for every L∞ coefficient direction,
now discharged unconditionally using Ahlfors–Bers dependence. -/
theorem rayFirstVariation_all (η : Coeff) : RayFirstVariation η := by
  intro w
  have da := (actualSolution_analytic (0:Coeff) (by simp) w).differentiableAt
  have dq : HasDerivAt (fun t : ℂ => t • η) η 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).smul_const η
  have h : HasFDerivAt (fun ν => actualSolution ν w) (fderiv ℂ (fun ν => actualSolution ν w) 0)
      ((0:ℂ) • η) := by simpa using da.hasFDerivAt
  have hd := h.comp_hasDerivAt 0 dq
  rw [actualSolution_fderiv_zero_apply] at hd
  have hr := hd.comp_ofReal
  apply hr.congr_of_eventuallyEq
  have near : ∀ᶠ t : ℝ in 𝓝 0, |t| * ‖η‖ < 1 :=
    (continuous_abs.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [near] with t ht
  symm
  change actualSolution ((t:ℂ) • η) w = rayAffine η t w
  rw [rayAffine,planeSolution_apply]
  change affine (solutionMap ((t:ℂ) • η)).val w =
    affine (solutionMap (rayCoeff η t).val).val w
  rw [rayCoeff_val ht]

end Quasiconformal.AhlforsBers
end
