/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.WeylFactor
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.MeasureTheory.Covering.Besicovitch

@[expose] public section
/-! # Image measure for admissible planar embeddings -/
noncomputable section
open Filter Topology Metric Set Complex MeasureTheory
namespace Surface.Weyl

variable {U A k : Set ℂ} {ν : Measure ℂ} [IsFiniteMeasureOnCompacts ν]
  {x y : ℂ} {R r : ℝ}

/-- Smooth the indicator of a closed ball by decreasing its outer radius. -/
private def cutoff (hr : 0 < r) (t : ℝ) : ContDiffBump (0 : ℂ) :=
  if h : r < t then ⟨r,t,hr,h⟩ else ⟨r,r+1,hr,by linarith⟩

private theorem cutoff_limit (ν : Measure ℂ) [IsFiniteMeasureOnCompacts ν]
    (hk : IsCompact k) (hr : 0 < r) (inc : closedBall y r ⊆ k) :
    Tendsto (fun t => ∫ z in k, cutoff hr t (z-y) ∂ν) (𝓝[>] r)
      (𝓝 (ν.real (closedBall y r))) := by
  have iden : ν.real (closedBall y r) =
      ∫ z in k, (closedBall y r).indicator (fun _ => (1 : ℝ)) z ∂ν := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def, measureReal_def, Measure.restrict_apply measurableSet_closedBall,
      inter_eq_left.mpr inc]
  rw [iden]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun t =>
      ((cutoff hr t).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cutoff hr t).nonneg]
      exact (cutoff hr t).le_one
  · exact integrableOn_const hk.measure_ne_top
  refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
  by_cases h : z ∈ closedBall y r
  · filter_upwards [self_mem_nhdsWithin] with t (ht : r < t)
    rw [indicator_of_mem h]
    symm
    apply (cutoff hr t).one_of_mem_closedBall
    simpa [cutoff,ht,dist_eq_norm] using h
  · have gt : r < dist z y := lt_of_not_ge (mt mem_closedBall.mpr h)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds gt)]
      with t (ht : r < t) (le : t < dist z y)
    rw [indicator_of_notMem h]
    symm
    apply (cutoff hr t).zero_of_le_dist
    simpa [cutoff,ht,dist_eq_norm] using le.le

/-- Real-valued holomorphic convolutions are locally constant. Passing
to ball indicators gives equal masses for any two sufficiently near centers. -/
private theorem mass_closedBall_eq (sub : closedBall x R ⊆ U) (hy : y ∈ ball x (R/2))
    (test : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∫ z, barD φ z ∂ν) = 0)
    (hr : 0 < r) (lt : r < R/2) :
    ν (closedBall x r) = ν (closedBall y r) := by
  have hx := mem_ball_self (x := x) (hr.trans lt)
  have hk := isCompact_closedBall x R
  apply (ENNReal.toReal_eq_toReal_iff' (isCompact_closedBall _ _).measure_ne_top
    (isCompact_closedBall _ _).measure_ne_top).mp
  apply tendsto_nhds_unique_of_eventuallyEq
    (cutoff_limit ν hk hr (closedBall_subset_closedBall (by linarith)))
    (cutoff_limit ν hk hr (closedBall_subset_closedBall' (by linarith [mem_ball.mp hy])))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds lt)]
    with t (ht : r < t) (tt : t < R/2)
  let b := cutoff hr t
  have sm : DifferentiableOn ℂ (smooth ν (closedBall x R) 1 b) (ball x (R/2)) := by
    intro z hz
    have hw : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ U → (∫ z, (1 : ℂ → ℂ) z * barD φ z ∂ν) = 0 := by
      simpa only [Pi.one_apply,one_mul] using test
    apply (smooth_diff hk sub continuousOn_const hw b ?_).differentiableWithinAt
    have bo : b.rOut = t := by simp [b,cutoff,ht]
    exact (ball_subset_ball' (by linarith [mem_ball.mp hz])).trans ball_subset_closedBall
  obtain ⟨w, hw⟩ := (sm.analyticOnNhd isOpen_ball).eq_const_of_im_eq_const
    (c₀ := 0) (by intro z _; rw [smooth_one, ofReal_im]) isOpen_ball
    ⟨⟨x,hx⟩,(convex_ball x (R/2)).isPreconnected⟩
  have h := (hw x hx).trans (hw y hy).symm
  rw [smooth_one,smooth_one] at h
  exact Complex.ofReal_injective h

private theorem full_density (op : IsOpen U) (ma : MeasurableSet A) (au : A ⊆ U)
    (pos : ∀ x ∈ U, ∀ r : ℝ, 0 < r → 0 < volume.restrict A (ball x r))
    (test : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∫ z, barD φ z ∂volume.restrict A) = 0) :
    volume.restrict A = volume.restrict U := by
  have dens := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume ma
  apply Measure.restrict_congr_set
  filter_upwards [dens] with x hx
  refine ⟨fun h => au h,fun xu => ?_⟩
  obtain ⟨R,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds xu)
  have pb := pos x xu (R/2) (half_pos hr)
  rw [Measure.restrict_apply measurableSet_ball] at pb
  have : NeZero (volume.restrict (ball x (R/2) ∩ A)) :=
    ⟨mt Measure.restrict_eq_zero.mp pb.ne'⟩
  obtain ⟨y,hy,dy⟩ := ((ae_restrict_mem (μ := volume) (s := ball x (R/2) ∩ A) (measurableSet_ball.inter ma)).and
    (ae_restrict_of_ae dens)).exists
  have h := tendsto_nhds_unique_of_eventuallyEq hx dy (by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hr))] with t (ht : 0 < t) ht'
    have eq := mass_closedBall_eq sub hy.1 test ht ht'
    rw [Measure.restrict_apply measurableSet_closedBall,
      Measure.restrict_apply measurableSet_closedBall,inter_comm,inter_comm _ A] at eq
    rw [eq,Measure.addHaar_closedBall_center volume x,Measure.addHaar_closedBall_center volume y])
  by_contra non
  simp [non,hy.2] at h

private theorem det_jac (T : ℂ →L[ℝ] ℂ) : T.det = jac T := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, jac]
  ring

/-- The change of variables formula for admissible embeddings whose
Jacobian is nonnegative and detects the vanishing of the derivative.
The area formula on the differentiability set gives a restricted volume.
The weak Cauchy–Riemann identity for that measure and full local support
then show that the omitted part of the image is null. -/
theorem jacobian_image {D : Set ℂ} {g : ℂ → ℂ} (op : IsOpen D)
    (hg : Admissible D g) (inj : InjOn g D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    (nonneg : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ g z))
    (zero : ∀ᵐ z : ℂ, z ∈ D → jac (fderiv ℝ g z) = 0 → fderiv ℝ g z = 0) :
    Measure.map g ((volume.restrict D).withDensity
      (fun z => ENNReal.ofReal (jac (fderiv ℝ g z)))) = volume.restrict (g '' D) := by
  let E := D ∩ {z | DifferentiableAt ℝ g z}
  have ed : E ⊆ D := inter_subset_left
  have me : MeasurableSet E :=
    op.measurableSet.inter (measurableSet_of_differentiableAt ℝ g)
  have eq : D =ᵐ[volume] E := by
    filter_upwards [hg.2.1] with z hz
    exact ⟨fun h => ⟨h,hz h⟩,fun h => h.1⟩
  have df : ∀ z ∈ E, HasFDerivWithinAt g (fderiv ℝ g z) E z := fun z hz =>
    (show DifferentiableAt ℝ g z from hz.2).hasFDerivAt.hasFDerivWithinAt
  have push : Measure.map g ((volume.restrict D).withDensity
      (fun z => ENNReal.ofReal (jac (fderiv ℝ g z)))) = volume.restrict (g '' E) := by
    rw [Measure.restrict_congr_set eq]
    refine Eq.trans ?_
      (map_withDensity_abs_det_fderiv_eq_addHaar volume me.nullMeasurableSet df (inj.mono ed))
    apply congrArg (Measure.map g)
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem me, ae_restrict_of_ae nonneg] with z hz hn
    rw [det_jac, abs_of_nonneg (hn (ed hz))]
  have meas := (hg.jac_integrable op).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine push.trans (full_density (og op Subset.rfl)
    (me.image_of_continuousOn_injOn (hg.1.mono ed) (inj.mono ed)) (image_mono ed) ?_ ?_)
  · rw [← push]
    exact push_positive op Subset.rfl hg.1 inj meas nonneg zero (hg.ibp op)
  · intro φ d k t
    rw [← push]
    refine (push_test op op Subset.rfl hg.1 inj meas nonneg (barD_continuous d)
      (fun z hz => barD_off (fun h => hz (t h)))).trans ?_
    have hc : Admissible D (fun _ => (1:ℂ)) := Admissible.smooth op contDiff_const
    have h := test_identity op hc hg inj og (Eventually.of_forall fun _ _ => by
      simp [wedge]) φ d k t
    simpa only [one_mul] using h

end Surface.Weyl
end
