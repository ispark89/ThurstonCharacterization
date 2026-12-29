/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.PoincareSeries
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section
open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace Teichmuller.Gardiner

/-- Area integrals in ordinary polar coordinates on a disk. The formula
includes the radial Jacobian and does not depend on integrability
outside the disk. -/
theorem disk_polar (f : ℂ → ℝ) (c : ℂ) {r : ℝ} (_hr : 0 < r)
    (hc : ContinuousOn f (closedBall c r)) :
    (∫ z in ball c r, f z) =
      ∫ t in Ioo 0 r, t * ∫ θ in Ioo (-Real.pi) Real.pi, f (circleMap c t θ) := by
  let F := (ball c r).indicator f
  have e : (fun z : ℂ => F (z+c)) = (ball 0 r).indicator (fun z => f (z+c)) := by
    ext z
    have ee : z+c ∈ ball c r ↔ z ∈ ball (0:ℂ) r := by simp [mem_ball,dist_eq_norm]
    by_cases hz : z ∈ ball (0:ℂ) r
    · rw [show F (z+c) = f (z+c) from indicator_of_mem (ee.mpr hz) _,indicator_of_mem hz]
    · rw [show F (z+c) = 0 from indicator_of_notMem (fun h => hz (ee.mp h)) _,indicator_of_notMem hz]
  have tran : (∫ z in ball c r, f z) = ∫ z, (ball 0 r).indicator (fun z => f (z+c)) z := by
    rw [← integral_indicator measurableSet_ball,← e]
    exact (integral_add_right_eq_self F c).symm
  rw [tran,← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  let R := Ioo (0:ℝ) r ×ˢ Ioo (-Real.pi) Real.pi
  let G (p : ℝ × ℝ) := p.1 * f (circleMap c p.1 p.2)
  have eq : EqOn (fun p : ℝ × ℝ => p.1 • (ball (0:ℂ) r).indicator
      (fun z => f (z+c)) (Complex.polarCoord.symm p))
      (R.indicator G) (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    have pol : Complex.polarCoord.symm p + c = circleMap c p.1 p.2 := by
      rw [Complex.polarCoord_symm_apply,circleMap,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
      ring
    have me : Complex.polarCoord.symm p ∈ ball (0:ℂ) r ↔ p ∈ R := by
      simp [R,mem_ball,dist_eq_norm,abs_of_pos hp0,hp0,hp.2]
    dsimp only
    by_cases h : p ∈ R
    · rw [indicator_of_mem (me.mpr h),indicator_of_mem h,pol]
      rfl
    · rw [indicator_of_notMem (fun hh => h (me.mp hh)),indicator_of_notMem h,smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) eq,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have sub : R ⊆ Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi := fun _ h => ⟨h.1.1,h.2⟩
  rw [inter_eq_right.mpr sub]
  change (∫ p, G p ∂((volume : Measure ℝ).prod volume).restrict (Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi)) = _
  rw [← Measure.prod_restrict]
  have con : ContinuousOn G (Icc 0 r ×ˢ Icc (-Real.pi) Real.pi) := by
    apply continuous_fst.continuousOn.mul
    apply hc.comp (by fun_prop)
    intro p hp
    rw [mem_closedBall,(mem_sphere.mp (circleMap_mem_sphere' c p.1 p.2)),abs_of_nonneg hp.1.1]
    exact hp.1.2
  have int : Integrable G ((volume.restrict (Ioo 0 r)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (con.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [integral_prod G int]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => integral_const_mul t _

/-- The sub-mean bound on holomorphic functions in the area norm. -/
theorem holomorphic_area_bound (f : ℂ → ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ closedBall c r, DifferentiableAt ℂ f z) :
    Real.pi * r^2 * ‖f c‖ ≤ ∫ z in ball c r, ‖f z‖ := by
  have co : ContinuousOn f (closedBall c r) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  rw [disk_polar _ _ hr co.norm]
  have ii : IntegrableOn (fun t => t * (2*Real.pi*‖f c‖)) (Ioo 0 r) :=
    ((by fun_prop : Continuous (fun t : ℝ => t * (2*Real.pi*‖f c‖))).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have ic : IntegrableOn (fun t => t * ∫ θ in Ioo (-Real.pi) Real.pi, ‖f (circleMap c t θ)‖) (Ioo 0 r) := by
    let G (p : ℝ × ℝ) := p.1 * ‖f (circleMap c p.1 p.2)‖
    have con : ContinuousOn G (Icc 0 r ×ˢ Icc (-Real.pi) Real.pi) := by
      apply continuous_fst.continuousOn.mul
      apply co.norm.comp (by fun_prop)
      intro p hp
      rw [mem_closedBall,(mem_sphere.mp (circleMap_mem_sphere' c p.1 p.2)),abs_of_nonneg hp.1.1]
      exact hp.1.2
    have int : Integrable G ((volume.restrict (Ioo 0 r)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact (con.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    exact int.integral_prod_left.congr (Eventually.of_forall fun t => integral_const_mul t _)
  have eq : (∫ t in Ioo 0 r, t * (2*Real.pi*‖f c‖)) = Real.pi * r^2 * ‖f c‖ := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_mul_const,integral_id]
    ring
  rw [← eq]
  apply integral_mono_ae ii ic
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply mul_le_mul_of_nonneg_left _ ht.1.le
  have d : DiffContOnCl ℂ f (ball c |t|) := by
    rw [abs_of_pos ht.1]
    refine ⟨?_,?_⟩
    · intro z hz
      exact (hf z (ball_subset_closedBall (ball_subset_ball ht.2.le hz))).differentiableWithinAt
    · rw [closure_ball c ht.1.ne']
      exact co.mono (closedBall_subset_closedBall ht.2.le)
  have av := norm_circleAverage_le_circleAverage_norm (f := f) (c := c) (R := t)
  rw [d.circleAverage] at av
  have avg : circleAverage (fun z => ‖f z‖) c t =
      (2 * Real.pi)⁻¹ * ∫ θ in Ioo (-Real.pi) Real.pi, ‖f (circleMap c t θ)‖ := by
    rw [circleAverage_eq_integral_add (-Real.pi),
      intervalIntegral.integral_comp_add_right (fun θ => ‖f (circleMap c t θ)‖)]
    rw [show 2 * Real.pi + -Real.pi = Real.pi by ring,zero_add,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo,smul_eq_mul]
  rw [avg] at av
  have pp : 0 < 2 * Real.pi := by positivity
  rw [inv_mul_eq_div] at av
  nlinarith [(le_div_iff₀ pp).mp av]


namespace InverseSheets
variable {ι : Type} [Countable ι] {U D : Set ℂ} (B : InverseSheets ι U D)

theorem term_differentiable (k : ℂ → ℂ) (dop : IsOpen D) (kh : DifferentiableOn ℂ k D)
    (i : ι) : DifferentiableOn ℂ (B.term k i) U := by
  intro z hz
  have ha := (B.hol i).analyticAt (B.open_base.mem_nhds hz)
  have ka := kh.analyticAt (dop.mem_nhds (B.maps i hz))
  exact ((ka.comp ha).mul (ha.deriv.pow 2)).differentiableAt.differentiableWithinAt

/-- The summands of the Poincaré trace converge normally on small
neighborhoods. This is obtained from their summable area masses, via
the disk sub-mean inequality. -/
theorem trace_local_bound (k : ℂ → ℂ) (dop : IsOpen D) (kh : DifferentiableOn ℂ k D)
    (ik : IntegrableOn k D) {x : ℂ} (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧ ∃ m : ι → ℝ, Summable m ∧
      ∀ i z, z ∈ ball x r → ‖B.term k i z‖ ≤ m i := by
  obtain ⟨R,hR,sub⟩ := Metric.isOpen_iff.mp B.open_base x hx
  let r := R/3
  have hr : 0 < r := by dsimp [r]; positivity
  have rr : r ≤ R := by dsimp [r]; linarith
  let m (i : ι) := (Real.pi * r^2)⁻¹ * ∫ y in U, ‖B.term k i y‖
  refine ⟨r,hr,(ball_subset_ball rr).trans sub,m,
    (B.summable_term_norm k B.open_base.measurableSet (Subset.rfl) ik).mul_left _,?_⟩
  intro i y hy
  have a : closedBall y r ⊆ U := by
    intro z hz
    apply sub
    rw [mem_ball] at hy ⊢
    have e := dist_triangle z y x
    have l := mem_closedBall.mp hz
    dsimp [r] at *
    linarith
  have v := holomorphic_area_bound (B.term k i) y hr (fun z hz =>
    (B.term_differentiable k dop kh i).differentiableAt (B.open_base.mem_nhds (a hz)))
  have int := (B.term_norm_integral k B.open_base.measurableSet (Subset.rfl) ik i).1.norm
  have u := setIntegral_mono_set int (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (fun _ hz => a (ball_subset_closedBall hz)))
  have pos : 0 < Real.pi * r^2 := by positivity
  change ‖B.term k i y‖ ≤ (Real.pi*r^2)⁻¹ * _
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ pos).mpr
  nlinarith [v.trans u]

theorem trace_summable (k : ℂ → ℂ) (dop : IsOpen D) (kh : DifferentiableOn ℂ k D)
    (ik : IntegrableOn k D) {x : ℂ} (hx : x ∈ U) :
    Summable (fun i => ‖B.term k i x‖) := by
  obtain ⟨r,hr,_,m,hs,bd⟩ := B.trace_local_bound k dop kh ik hx
  exact hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => bd i x (mem_ball_self hr))

theorem trace_differentiable (k : ℂ → ℂ) (dop : IsOpen D) (kh : DifferentiableOn ℂ k D)
    (ik : IntegrableOn k D) : DifferentiableOn ℂ (B.trace k) U := by
  intro x hx
  obtain ⟨r,hr,sub,m,hs,bd⟩ := B.trace_local_bound k dop kh ik hx
  have d := Complex.differentiableOn_tsum_of_summable_norm hs
    (fun i => (B.term_differentiable k dop kh i).mono sub) isOpen_ball bd
  exact (d.differentiableAt (ball_mem_nhds x hr)).differentiableWithinAt

end InverseSheets
end Teichmuller.Gardiner
end
