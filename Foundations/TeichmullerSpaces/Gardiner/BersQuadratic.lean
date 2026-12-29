/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.BersTraceIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate ENNReal NNReal
noncomputable section
namespace Teichmuller.Gardiner

/-- A locally integrable holomorphic coefficient on a punctured disk
has at worst a simple pole. The area estimate first removes the
singularity of the coefficient multiplied by the square of the
local coordinate. The resulting analytic function vanishes there. -/
theorem integrable_simple_pole (f : ℂ → ℂ) (a : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ z ∈ ball a r \ {a}, AnalyticAt ℂ f z) (hi : Integrable f volume) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u a ∧
      ∀ᶠ z in 𝓝[≠] a, (z-a)*f z = u z := by
  let g (z : ℂ) := (z-a)^2 * f z
  have ga : g a = 0 := by simp [g]
  have vol : Tendsto (fun z : ℂ => volume (ball a (2*‖z-a‖))) (𝓝 a) (𝓝 0) := by
    simp_rw [Complex.volume_ball]
    have c : Continuous (fun z : ℂ => ENNReal.ofReal (2*‖z-a‖)^2 * (NNReal.pi : ℝ≥0∞)) := by
      exact (ENNReal.continuous_mul_const (a := (NNReal.pi : ℝ≥0∞)) (by simp)).comp ((ENNReal.continuous_pow 2).comp (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous (fun z : ℂ => 2*‖z-a‖))))
    have h := c.continuousAt (x := a)
    unfold ContinuousAt at h
    simpa using h
  have it := hi.norm.tendsto_setIntegral_nhds_zero vol
  have bd : ∀ᶠ z in 𝓝 a, ‖g z‖ ≤ (4/Real.pi) * ∫ w in ball a (2*‖z-a‖), ‖f w‖ := by
    filter_upwards [ball_mem_nhds a (show 0 < r/2 by linarith)] with z hz
    by_cases e : z = a
    · subst z
      rw [ga,norm_zero]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    have zn : 0 < ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    let s := ‖z-a‖/2
    have sp : 0 < s := by dsimp [s]; positivity
    have sub : closedBall z s ⊆ ball a r \ {a} := by
      intro v hv
      have lt := dist_triangle v z a
      have d := mem_closedBall.mp hv
      rw [mem_ball,dist_eq_norm] at hz
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at lt
      have ne : v ≠ a := by
        intro eq
        rw [eq,dist_comm a z,dist_eq_norm] at d
        dsimp [s] at d
        linarith
      refine ⟨?_,ne⟩
      rw [mem_ball,dist_eq_norm]
      rw [dist_eq_norm] at d
      dsimp [s] at d
      linarith
    have c : ball z s ⊆ ball a (2*‖z-a‖) := by
      intro v hv
      have lt := dist_triangle v z a
      have d := mem_ball.mp hv
      rw [mem_ball,dist_eq_norm]
      rw [dist_eq_norm] at d
      simp only [dist_eq_norm] at lt
      dsimp [s] at d
      linarith
    have area := (holomorphic_area_bound f z sp (fun v hv => (hf v (sub hv)).differentiableAt)).trans
      (setIntegral_mono_set (hi.norm.integrableOn (s := ball a (2*‖z-a‖)))
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ h => c h))
    have pp : 0 < Real.pi := Real.pi_pos
    change ‖(z-a)^2*f z‖ ≤ _
    rw [norm_mul,norm_pow]
    have h : Real.pi / 4 * (‖z-a‖^2 * ‖f z‖) ≤ ∫ w in ball a (2*‖z-a‖), ‖f w‖ := by
      convert area using 1
      dsimp [s]
      ring
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ pp).mpr
    nlinarith
  have gc : ContinuousAt g a := by
    rw [ContinuousAt,ga,tendsto_zero_iff_norm_tendsto_zero]
    have lim : Tendsto (fun z : ℂ => (4/Real.pi) * ∫ w in ball a (2*‖z-a‖), ‖f w‖) (𝓝 a) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul it
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (Eventually.of_forall fun _ => norm_nonneg _) bd
  have gd : DifferentiableOn ℂ g (ball a r) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds a hr)).mp
      ⟨fun z hz => (((analyticAt_id.sub analyticAt_const).pow 2).mul (hf z hz)).differentiableAt.differentiableWithinAt,gc⟩
  have ana := gd.analyticAt (ball_mem_nhds a hr)
  refine ⟨dslope g a,ana.dslope a,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have ne : z-a ≠ 0 := sub_ne_zero.mpr hz
  rw [dslope_of_ne _ hz,slope,ga,vsub_eq_sub,sub_zero,show g z = (z-a)^2*f z from rfl,smul_eq_mul]
  field_simp

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

namespace HyperbolicMotionData
variable (H : HyperbolicMotionData M)

/-- Push an integrable holomorphic quadratic differential from the upper
half-plane to the finite-type punctured surface. -/
def pushQuadratic (fin : P.Finite) (k : ℂ → ℂ)
    (kh : DifferentiableOn ℂ k Collar.halfPlane) (ik : IntegrableOn k Collar.halfPlane) :
    QuadraticDifferential (M.f '' P) where
  coeff := H.traceCoeff k
  zero_off := by
    intro e z h
    apply H.traceCoeff_zero
    rintro ⟨a,b⟩
    exact h.elim (fun h => h a) (fun h => b h)
  analytic := fun e z hz hp => H.traceCoeff_analytic fin k kh ik e ⟨hz,hp⟩
  overlap := H.traceCoeff_overlap k
  simple := by
    intro e a ha hp
    let A := e.val '' ((M.f '' P) ∩ e.val.source)
    have fa : A.Finite := ((fin.image M.f).subset inter_subset_left).image _
    have hA : a ∈ A := ⟨e.val.symm a,⟨hp,e.val.map_target ha⟩,e.val.right_inv ha⟩
    have op : IsOpen (e.val.target \ (A \ {a})) := e.val.open_target.sdiff (fa.sdiff).isClosed
    have hm : a ∈ e.val.target \ (A \ {a}) := ⟨ha,fun h => h.2 rfl⟩
    obtain ⟨r,hr,sr⟩ := Metric.isOpen_iff.mp op a hm
    have hana : ∀ z ∈ ball a r \ {a}, AnalyticAt ℂ (H.traceCoeff k e) z := by
      intro z hz
      have h := sr hz.1
      refine H.traceCoeff_analytic fin k kh ik e ⟨h.1,?_⟩
      intro he
      exact h.2 ⟨⟨e.val.symm z,⟨he,e.val.map_target h.1⟩,e.val.right_inv h.1⟩,hz.2⟩
    have int := (H.trace_chart_integral fin k ik e (H.regularTarget_open fin e).measurableSet (Subset.rfl)).1
    have eq : H.traceCoeff k e = (H.regularTarget e).indicator (H.traceCoeff k e) := by
      ext z
      by_cases hz : z ∈ H.regularTarget e
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz,H.traceCoeff_zero k e _ hz]
    have h : Integrable (H.traceCoeff k e) volume := eq ▸ (integrable_indicator_iff (H.regularTarget_open fin e).measurableSet).mpr int
    exact integrable_simple_pole _ _ _ hr hana h
  integrable := fun e => (H.traceCoeff_integrable fin k ik e).norm

def bersQuadratic (fin : P.Finite) (w : ℂ) (hw : w.im < 0) :
    QuadraticDifferential (M.f '' P) :=
  H.pushQuadratic fin (bersKernel w) (bersKernel_hol hw) (bersKernel_integrable hw)

end HyperbolicMotionData
end Teichmuller.Gardiner
end
