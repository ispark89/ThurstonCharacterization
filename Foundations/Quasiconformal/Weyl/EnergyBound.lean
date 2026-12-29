/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.LocalEnergy
public import Foundations.Quasiconformal.Rings.RingRound
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
/-! # From oscillation to local L² bounds for directional differences

Restrict f to a compact neighborhood of the test set. Pull area back
along this embedding and count how often each point occurs in the
moving ball. The averaged multiplicity is the area of one such ball.
This avoids any assumption on the area distortion of null sets. -/
open MeasureTheory Topology Filter Set Metric
open scoped ENNReal
noncomputable section
namespace Surface.Weyl

theorem pullArea {t : Set ℂ} (ht : IsCompact t) {f : ℂ → ℂ}
    (cf : ContinuousOn f t) (inj : InjOn f t) :
    ∃ ν : Measure ℂ, IsFiniteMeasure ν ∧
      ∀ s : Set ℂ, MeasurableSet s → s ⊆ t → ν s = volume (f '' s) := by
  let : CompactSpace t := isCompact_iff_compactSpace.mp ht
  have emb : MeasurableEmbedding (t.domRestrict f) :=
    (cf.domRestrict.isClosedEmbedding inj.injective).measurableEmbedding
  let ν := (volume.comap (t.domRestrict f)).map (Subtype.val : t → ℂ)
  have eq (s : Set ℂ) (hs : MeasurableSet s) : ν s = volume (f '' (s ∩ t)) := by
    unfold ν
    rw [Measure.map_apply measurable_subtypeVal hs,emb.comap_apply]
    congr 1
    ext u
    constructor
    · rintro ⟨z,h,rfl⟩
      exact ⟨z.val,⟨h,z.property⟩,rfl⟩
    · rintro ⟨z,⟨h,m⟩,rfl⟩
      exact ⟨⟨z,m⟩,h,rfl⟩
  refine ⟨ν,⟨?_⟩,fun s hs sub => ?_⟩
  · rw [eq _ MeasurableSet.univ,univ_inter]
    exact (ht.image_of_continuousOn cf).measure_lt_top
  · rw [eq s hs,inter_eq_left.mpr sub]

private theorem averageBall (ν : Measure ℂ) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) :
    (∫⁻ z : ℂ, ν (ball z r)) =
      ENNReal.ofReal (r ^ 2) * volume (ball (0:ℂ) 1) * ν univ := by
  let H (z w : ℂ) := (ball z r).indicator (fun _ => (1:ℝ≥0∞)) w
  have meas : Measurable (Function.uncurry H) := by
    change Measurable ({p : ℂ × ℂ | dist p.2 p.1 < r}.indicator (fun _ => (1:ℝ≥0∞)))
    exact measurable_const.indicator
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have hx (z : ℂ) : (∫⁻ w, H z w ∂ν) = ν (ball z r) :=
    lintegral_indicator_one measurableSet_ball
  have hy (w : ℂ) : (∫⁻ z, H z w) = volume (ball w r) := by
    rw [← lintegral_indicator_one measurableSet_ball]
    apply lintegral_congr
    intro z
    by_cases h : dist w z < r
    · simp only [H,indicator_of_mem (show w ∈ ball z r from h),
        indicator_of_mem (show z ∈ ball w r by rw [mem_ball,dist_comm]; exact h),Pi.one_apply]
    · simp only [H,indicator_of_notMem (show w ∉ ball z r from h),
        indicator_of_notMem (show z ∉ ball w r by rw [mem_ball,dist_comm]; exact h)]
  simp_rw [← hx]
  rw [lintegral_lintegral_swap meas.aemeasurable]
  simp_rw [hy,Measure.addHaar_ball_of_pos volume _ hr,Complex.finrank_real_complex]
  exact lintegral_const _

private theorem averageBound (ν : Measure ℂ) [IsFiniteMeasure ν] {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) {s : Set ℂ} (hs : IsCompact s) {g : ℂ → ℝ}
    (cg : ContinuousOn g s) (hg : ∀ z, 0 ≤ g z)
    (bound : ∀ z ∈ s, g z ≤ c * ν.real (ball z r)) :
    (∫ z in s, g z) ≤ c * (r ^ 2 * volume.real (ball (0:ℂ) 1) * ν.real univ) := by
  have fin : ENNReal.ofReal c * (ENNReal.ofReal (r ^ 2) *
      volume (ball (0:ℂ) 1) * ν univ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) (measure_ne_top ν _))
  have ub : (∫⁻ z in s, ENNReal.ofReal (g z)) ≤ ENNReal.ofReal c *
      (ENNReal.ofReal (r ^ 2) * volume (ball (0:ℂ) 1) * ν univ) := by
    rw [← averageBall ν hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (setLIntegral_le_lintegral s _)
    apply setLIntegral_mono' hs.measurableSet
    intro z hz
    refine (ENNReal.ofReal_le_ofReal (bound z hz)).trans ?_
    rw [ENNReal.ofReal_mul hc,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top ν _)]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg)
    (cg.aestronglyMeasurable hs.measurableSet)]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal (sq_nonneg r),measureReal_def] using ENNReal.toReal_mono fin ub

/-- A pointwise area bound for the oscillation gives local uniform
quadratic energy bounds for directional differences. -/
theorem localEnergy_of_osc {D : Set ℂ} {f : ℂ → ℂ}
    (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D)
    (osc : ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℂ) (r : ℝ), 0 < r →
      Metric.closedBall x (4*r) ⊆ D → dist y x ≤ r →
      dist (f y) (f x) ^ 2 ≤ C * volume.real (f '' Metric.ball x (4*r))) :
    LocalEnergy D f := by
  intro s hs sub a ha
  obtain ⟨C,hC,bo⟩ := osc
  obtain ⟨δ,hδ,inc⟩ := hs.exists_cthickening_subset_open op sub
  obtain ⟨ν,hν,eq⟩ := pullArea hs.cthickening (cf.mono inc) (inj.mono inc)
  refine ⟨16*C * volume.real (ball (0:ℂ) 1) * ν.real univ,?_⟩
  have lim : Tendsto step atTop (𝓝 0) := by
    unfold step
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [lim.eventually (gt_mem_nhds (show 0 < δ/4 by positivity))] with n hn
  have pos : 0 < step n := by unfold step; positivity
  have small : 4 * step n ≤ δ := by
    change step n < δ/4 at hn
    linarith
  have near (z : ℂ) (hz : z ∈ s) : closedBall z (4*step n) ⊆ cthickening δ s :=
    (closedBall_subset_cthickening hz _).trans (cthickening_mono small _)
  have len (z : ℂ) : dist (z + step n • a) z = step n := by
    rw [add_comm,dist_add_self_left,norm_smul,ha,Real.norm_eq_abs,abs_of_pos pos,mul_one]
  have maps : MapsTo (fun z => z + step n • a) s D := by
    intro z hz
    apply inc (near z hz _)
    rw [mem_closedBall,len]
    linarith
  have continuous : ContinuousOn (diff f a n) s :=
    ((cf.comp (continuous_id.add continuous_const).continuousOn maps).sub
      (cf.mono sub)).const_mul _
  have bound (z : ℂ) (hz : z ∈ s) : ‖diff f a n z‖ ^ 2 ≤
      ((step n)⁻¹ ^ 2 * C) * ν.real (ball z (4*step n)) := by
    have b := bo z (z + step n • a) (step n) pos ((near z hz).trans inc) (len z).le
    rw [dist_eq_norm] at b
    rw [diff,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,
      mul_pow,mul_assoc,measureReal_def,eq _ measurableSet_ball
        (ball_subset_closedBall.trans (near z hz))]
    exact mul_le_mul_of_nonneg_left b (sq_nonneg _)
  refine (averageBound ν (by positivity) (by positivity) hs (continuous.norm.pow 2)
    (fun _ => sq_nonneg _) bound).trans_eq ?_
  field_simp
  ring

end Surface.Weyl
end
