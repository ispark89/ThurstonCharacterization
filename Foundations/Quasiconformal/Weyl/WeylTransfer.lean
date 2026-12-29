/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.WeylTest
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
/-! # Transferring weak Cauchy–Riemann identities by a Jacobian measure

An open injection g transports its local nonnegative Jacobian to a
measure on the image. On any open set of zero mass the weak derivative
of g vanishes. Weyl regularity for Lebesgue measure and continuity of the
holomorphic derivative would force g to be constant there. This proves
local full support without a change-of-variables formula for g.
-/

open Filter Topology Metric Set Complex MeasureTheory
noncomputable section
namespace Surface.Weyl


theorem barD_continuous {φ : ℂ → ℂ} (d : ContDiff ℝ 1 φ) :
    Continuous (barD φ) :=
  ((d.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
    (continuous_const.mul ((d.continuous_fderiv one_ne_zero).clm_apply continuous_const))

theorem barD_off {φ : ℂ → ℂ} {x : ℂ} (h : x ∉ tsupport φ) :
    barD φ x = 0 := by
  simp [barD, fderiv_of_notMem_tsupport ℝ h]

private theorem barD_integral (φ : ℂ → ℂ) (d : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    (∫ z, barD φ z) = 0 := by
  have i (e : ℂ) : Integrable (fun z => fderiv ℝ φ z e) :=
    ((d.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((k.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L e) rfl)
  have val (e : ℂ) : (∫ z, fderiv ℝ φ z e) = 0 := by
    have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : ℂ => (1:ℂ)) (g := φ) (v := e) (by simp)
      (by simpa only [one_mul] using i e)
      (by simpa only [one_mul] using d.continuous.integrable_of_hasCompactSupport (μ := volume) k)
      (fun _ _ => differentiableAt_const _) (fun x _ => d.differentiable one_ne_zero x)
    simpa using hb
  unfold barD
  rw [integral_add (i 1) ((i I).const_mul I), integral_const_mul, val, val, mul_zero, add_zero]

/-- Distributional Weyl lemma for continuous functions with respect to area. -/
theorem holomorphic_of_weak_CR {D : Set ℂ} (op : IsOpen D) {g : ℂ → ℂ}
    (cg : ContinuousOn g D)
    (test : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ z, g z * barD φ z) = 0) : ∀ z ∈ D, DifferentiableAt ℂ g z :=
  holomorphic_of_tests op volume (fun y _ _ hr => measure_ball_pos volume y hr) cg
    (fun φ d k _ => barD_integral φ d k) test

variable {D A : Set ℂ} {f g w : ℂ → ℂ}

private theorem no_flat_ball (cg : ContinuousOn g D) (inj : InjOn g D)
    (ibp : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ z in D, g z * barD φ z) = - ∫ z in D, barD g z * φ z)
    {x : ℂ} {r : ℝ} (hr : 0 < r) (sub : ball x r ⊆ D)
    (flat : ∀ᵐ z : ℂ, z ∈ ball x r → fderiv ℝ g z = 0) : False := by
  have hol : ∀ z ∈ ball x r, DifferentiableAt ℂ g z := by
    apply holomorphic_of_weak_CR isOpen_ball (cg.mono sub)
    intro φ d k h
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
        (fun z hz => by rw [barD_off (φ := φ) (x := z) (fun hz' => hz (sub (h hz'))), mul_zero]),
      ibp φ d k (h.trans sub)]
    have eq : (fun z => barD g z * φ z) =ᵐ[volume.restrict D] 0 := by
      filter_upwards [ae_restrict_of_ae flat] with z hz
      by_cases ht : z ∈ tsupport φ
      · simp [barD,hz (h ht)]
      · simp [image_eq_zero_of_notMem_tsupport ht]
    simp [integral_congr_ae eq]
  have on : DifferentiableOn ℂ g (ball x r) :=
    fun z hz => (hol z hz).differentiableWithinAt
  have eq : deriv g =ᵐ[volume.restrict (ball x r)] 0 := by
    apply (ae_restrict_iff' measurableSet_ball).mpr
    filter_upwards [flat] with z hz h
    have e := (hol z h).hasDerivAt.complexToReal_fderiv.fderiv
    rw [hz h] at e
    simpa using (congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) e).symm
  have der := Measure.eqOn_open_of_ae_eq eq isOpen_ball (on.deriv isOpen_ball).continuousOn
    continuousOn_const
  obtain ⟨y,hy,ne⟩ := ((eventually_mem_set.mpr
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr) : ball x r ∈ 𝓝[≠] x)).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have hx : x ∈ ball x r := mem_ball_self hr
  exact ne (inj (sub hy) (sub hx) (isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball x r).isPreconnected on der hy hx))

private theorem continuous_factor (op : IsOpen D) (cf : ContinuousOn f D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    (comp : EqOn (w ∘ g) f D) : ContinuousOn w (g '' D) := by
  rintro _ ⟨x,hx,rfl⟩
  apply ContinuousAt.continuousWithinAt
  refine tendsto_def.mpr fun s hs => ?_
  have pre : f ⁻¹' s ∈ 𝓝 x := (cf.continuousAt (op.mem_nhds hx)).preimage_mem_nhds
    (by rwa [← comp hx])
  obtain ⟨t,sub,ot,xt⟩ := _root_.mem_nhds_iff.mp (inter_mem pre (op.mem_nhds hx))
  have td := sub.trans inter_subset_right
  apply mem_of_superset ((og ot td).mem_nhds (mem_image_of_mem g xt))
  rintro _ ⟨z,hz,rfl⟩
  change w (g z) ∈ s
  rw [show w (g z) = f z from comp (td hz)]
  exact (sub hz).1

theorem push_test (op : IsOpen D) (oa : IsOpen A) (ad : A ⊆ D) (cg : ContinuousOn g D)
    (inj : InjOn g D) {J : ℂ → ℝ}
    (m : AEMeasurable (fun z => ENNReal.ofReal (J z)) (volume.restrict A))
    (nonneg : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ J z)
    {G : ℂ → ℂ} (cG : Continuous G) (off : ∀ x ∉ g '' A, G x = 0) :
    (∫ y, G y ∂Measure.map g ((volume.restrict A).withDensity (fun z => ENNReal.ofReal (J z)))) =
      ∫ z in D, G (g z) * J z := by
  have mg := ((cg.mono ad).aemeasurable oa.measurableSet (μ := volume)).mono_ac
    (withDensity_absolutelyContinuous _ (fun z => ENNReal.ofReal (J z)))
  rw [integral_map mg cG.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ m (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  have eq : (∫ z in A, G (g z) * J z) = ∫ z in D, G (g z) * J z := by
    rw [← integral_indicator op.measurableSet, ← integral_indicator oa.measurableSet]
    congr 1
    funext z
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem (ad hz)]
    rw [indicator_of_notMem hz]
    by_cases hd : z ∈ D
    · have out : g z ∉ g '' A := by
        rintro ⟨w,hw,e⟩
        exact hz (inj (ad hw) hd e ▸ hw)
      rw [indicator_of_mem hd,off _ out, zero_mul]
    rw [indicator_of_notMem hd]
  rw [← eq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem oa.measurableSet, ae_restrict_of_ae nonneg] with z hz nn
  rw [ENNReal.toReal_ofReal (nn (ad hz)),Complex.real_smul,mul_comm]

theorem push_positive (oa : IsOpen A) (ad : A ⊆ D) (cg : ContinuousOn g D)
    (inj : InjOn g D) {J : ℂ → ℝ}
    (m : AEMeasurable (fun z => ENNReal.ofReal (J z)) (volume.restrict A))
    (nonneg : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ J z)
    (zero : ∀ᵐ z : ℂ, z ∈ D → J z = 0 → fderiv ℝ g z = 0)
    (ibp : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ z in D, g z * barD φ z) = - ∫ z in D, barD g z * φ z) :
    ∀ y ∈ g '' A, ∀ r : ℝ, 0 < r →
      0 < Measure.map g ((volume.restrict A).withDensity (fun z => ENNReal.ofReal (J z))) (ball y r) := by
  rintro _ ⟨x,hx,rfl⟩ r hr
  have mg := ((cg.mono ad).aemeasurable oa.measurableSet (μ := volume)).mono_ac
    (withDensity_absolutelyContinuous _ (fun z => ENNReal.ofReal (J z)))
  rw [Measure.map_apply_of_aemeasurable mg measurableSet_ball]
  apply pos_iff_ne_zero.mpr
  intro null
  let ρ := (volume.restrict A).withDensity (fun z => ENNReal.ofReal (J z))
  have out : ∀ᵐ z ∂ρ, g z ∉ ball (g x) r := by
    rw [ae_iff]
    simp only [not_not]
    exact null
  have away := (ae_restrict_iff' oa.measurableSet).mp ((ae_withDensity_iff' m).mp out)
  have pre : g ⁻¹' ball (g x) r ∈ 𝓝 x :=
    ((cg.mono ad).continuousAt (oa.mem_nhds hx)).preimage_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨δ,d,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem pre (oa.mem_nhds hx))
  exact no_flat_ball cg inj ibp d ((sub.trans inter_subset_right).trans ad) (by
    filter_upwards [away, nonneg, zero] with z hz nn zz h
    have ha := (sub h).2
    have hd := ad ha
    have eq : ENNReal.ofReal (J z) = 0 := not_not.mp fun ne => hz ha ne (sub h).1
    exact zz hd (le_antisymm (ENNReal.ofReal_eq_zero.mp eq) (nn hd)))

/-- Passing to the image requires no area formula, a.e. inverse derivative
or Lusin N property. The two integral identities give the unweighted and
weighted Cauchy–Riemann tests for the same locally supported measure. -/
theorem transfer (op : IsOpen D) (cf : ContinuousOn f D)
    (cg : ContinuousOn g D) (inj : InjOn g D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    (comp : EqOn (w ∘ g) f D) {J : ℂ → ℝ} (int : LocallyIntegrableOn J D)
    (nonneg : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ J z)
    (zero : ∀ᵐ z : ℂ, z ∈ D → J z = 0 → fderiv ℝ g z = 0)
    (ibp : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ z in D, g z * barD φ z) = - ∫ z in D, barD g z * φ z)
    (one : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ g '' D →
      (∫ z in D, barD φ (g z) * J z) = 0)
    (prod : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ g '' D →
      (∫ z in D, f z * barD φ (g z) * J z) = 0) :
    ∀ z ∈ D, DifferentiableAt ℂ w (g z) := by
  intro x hx
  have cw := continuous_factor op cf og comp
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  let A := ball x r
  have oa : IsOpen A := isOpen_ball
  have ad : A ⊆ D := ball_subset_closedBall.trans sub
  have ia : IntegrableOn J A :=
    (int.integrableOn_compact_subset sub (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  let m (z : ℂ) := ENNReal.ofReal (J z)
  let ρ := (volume.restrict A).withDensity m
  have nn : 0 ≤ᵐ[volume.restrict A] J :=
    (ae_restrict_iff' oa.measurableSet).mpr (nonneg.mono fun _ h hz => h (ad hz))
  have : IsFiniteMeasure ρ := by
    constructor
    unfold ρ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal nn).mp ia.hasFiniteIntegral
  have meas : AEMeasurable m (volume.restrict A) := ia.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have inc : g '' A ⊆ g '' D := image_mono ad
  have openA := og oa ad
  refine holomorphic_of_tests openA (Measure.map g ρ) (push_positive oa ad cg inj meas nonneg zero ibp)
    (cw.mono inc) ?_ ?_ _ (mem_image_of_mem g (mem_ball_self hr))
  · intro φ d k t
    exact (push_test op oa ad cg inj meas nonneg (barD_continuous d)
      (fun z hz => barD_off (fun h => hz (t h)))).trans (one φ d k (t.trans inc))
  · intro φ d k t
    have cont : Continuous (fun z => w z * barD φ z) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      by_cases h : z ∈ tsupport φ
      · exact ((cw.mono inc).continuousAt (openA.mem_nhds (t h))).mul
          (barD_continuous d).continuousAt
      apply (continuousAt_const (y := (0:ℂ))).congr
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.eventually_mem h] with a ha
      simp [barD_off (show a ∉ tsupport φ from ha)]
    refine (push_test op oa ad cg inj meas nonneg cont (fun z hz => by
      rw [barD_off (φ := φ) (x := z) (fun h => hz (t h)),mul_zero])).trans ?_
    refine Eq.trans ?_ (prod φ d k (t.trans inc))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem op.measurableSet] with z hz
    rw [show w (g z) = f z from comp hz]

end Surface.Weyl
end
