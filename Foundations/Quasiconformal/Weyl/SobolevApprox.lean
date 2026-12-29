/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.SobolevPlane
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section
/-! # Local smooth approximation of continuous Sobolev maps

On a fixed compact subset of an open set, the mollifications converge uniformly.
Their first derivatives converge weakly in L² to the prescribed distributional
derivatives. We first truncate on a larger compact set, so no extension hypothesis
on the boundary of the domain is needed.
-/
open MeasureTheory ContinuousLinearMap Filter Topology Set Metric
open scoped Convolution
noncomputable section
namespace Surface.Weyl

variable {D K s : Set ℂ} {f g X Y : ℂ → ℂ} {a : ℂ}

private def mollify (b : ContDiffBump (0 : ℂ)) (g : ℂ → ℂ) : ℂ → ℂ :=
  b.normed volume ⋆[lsmul ℝ ℝ, volume] g

private theorem mollify_C1 (b : ContDiffBump (0 : ℂ)) (hg : Integrable g) :
    ContDiff ℝ 1 (mollify b g) := by
  exact b.hasCompactSupport_normed.contDiff_convolution_left (n := 1)
    (lsmul ℝ ℝ) b.contDiff_normed hg.locallyIntegrable

/-- The pointwise Jensen bound for the positive unit-mass kernel. -/
private theorem mollify_sq (b : ContDiffBump (0 : ℂ)) (hg : Integrable g)
    (hi : Integrable (fun z => ‖g z‖ ^ 2)) (x : ℂ) :
    ‖mollify b g x‖ ^ 2 ≤
      (b.normed volume ⋆[lsmul ℝ ℝ, volume] fun z => ‖g z‖ ^ 2) x := by
  let B := b.normed volume
  have hb : Integrable B := b.integrable_normed
  have hb' : (∫ t, B t) = 1 := b.integral_normed
  have hn : ∀ t, 0 ≤ B t := b.nonneg_normed
  have k : Integrable (fun t => B t * ‖g (x-t)‖) :=
    (b.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      b.continuous_normed hg.norm.locallyIntegrable x).integrable
  have j : Integrable (fun t => B t * ‖g (x-t)‖ ^ 2) :=
    (b.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      b.continuous_normed hi.locallyIntegrable x).integrable
  let A := ∫ t, B t * ‖g (x-t)‖
  have le : ‖mollify b g x‖ ≤ A := by
    rw [mollify, convolution_lsmul]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed t)]
  refine (pow_le_pow_left₀ (norm_nonneg _) le 2).trans ?_
  have p : (∫ t, (2*A) * (B t * ‖g (x-t)‖)) ≤
      ∫ t, B t * ‖g (x-t)‖ ^ 2 + B t * A ^ 2 := by
    apply integral_mono (k.const_mul _) (j.add (hb.mul_const _))
    intro t
    change (2*A) * (B t * ‖g (x-t)‖) ≤ B t * ‖g (x-t)‖ ^ 2 + B t * A ^ 2
    nlinarith only [mul_nonneg (hn t) (sq_nonneg (A - ‖g (x-t)‖))]
  rw [integral_const_mul, integral_add j (hb.mul_const _), integral_mul_const, hb'] at p
  change A ^ 2 ≤ ∫ t, B t * ‖g (x-t)‖ ^ 2
  unfold A at *
  linarith

private theorem mollify_bound (b : ContDiffBump (0 : ℂ)) (hg : Integrable g)
    (hi : Integrable (fun z => ‖g z‖ ^ 2)) (s : Set ℂ) :
    (∫ z in s, ‖mollify b g z‖ ^ 2) ≤ ∫ z, ‖g z‖ ^ 2 := by
  have hb : Integrable (b.normed volume) := b.integrable_normed
  have j := hb.integrable_convolution (lsmul ℝ ℝ) hi
  have p := mollify_sq b hg hi
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    j.integrableOn (Eventually.of_forall p)).trans ?_
  refine (setIntegral_le_integral j (Eventually.of_forall fun z =>
    (sq_nonneg _).trans (p z))).trans_eq ?_
  rw [integral_convolution _ hb hi, b.integral_normed, lsmul_apply, one_smul]

private theorem extend_L1 (cp : IsCompact K) (h : MemLp g 2 (volume.restrict K)) :
    Integrable (K.indicator g) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact cp.measure_lt_top⟩
  exact (integrable_indicator_iff cp.measurableSet).mpr (h.integrable (by norm_num))

private theorem extend_pair (sub : K ⊆ D) (off : ∀ t ∉ K, g t = 0) :
    (∫ t in D, f t * g t) = ∫ t, K.indicator f t * g t := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
    rw [off t (mt (@sub t) ht), mul_zero])]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  by_cases h : t ∈ K
  · simp [h]
  · simp [off t h]

/-- A translated reflected kernel is an admissible test as long as its ball
lies in the compact region where we did not truncate. -/
private theorem mollify_partial (b : ContDiffBump (0 : ℂ)) (cp : IsCompact K)
    (sub : K ⊆ D) (hi : Integrable (K.indicator f)) (weak : IsWeakPartial D f a g)
    (x : ℂ) (ball : Metric.ball x b.rOut ⊆ K) :
    fderiv ℝ (mollify b (K.indicator f)) x a = mollify b (K.indicator g) x := by
  let B := b.normed volume
  let φ (t : ℂ) : ℂ := B (x - t)
  have cb : ContDiff ℝ 1 B := b.contDiff_normed (n := 1)
  have hb : HasCompactSupport B := b.hasCompactSupport_normed
  have cφ : ContDiff ℝ 1 φ :=
    Complex.ofRealCLM.contDiff.comp (cb.comp (contDiff_const.sub contDiff_id))
  have ss : Function.support φ ⊆ K := by
    intro t ht
    apply ball
    have hx : x - t ∈ Function.support B := fun h => ht (by simp [φ,h])
    rw [show Function.support B = Metric.ball 0 b.rOut from b.support_normed_eq] at hx
    simpa only [Metric.mem_ball, dist_zero_right, dist_eq_norm_sub' t x] using hx
  have ts : tsupport φ ⊆ K := closure_minimal ss cp.isClosed
  have e := weak φ cφ (HasCompactSupport.of_support_subset_isCompact cp ss) (ts.trans sub)
  rw [extend_pair sub (g := fun t => fderiv ℝ φ t a) (fun t ht => by
    simp [(zero_off (mt (@ts t) ht)).2]),
    extend_pair sub (g := φ) (fun t ht => (zero_off (mt (@ts t) ht)).1)] at e
  have dφ (t : ℂ) : fderiv ℝ φ t a = -((fderiv ℝ B (x - t) a : ℝ) : ℂ) := by
    have d := Complex.ofRealCLM.hasFDerivAt.comp t
      ((cb.differentiable one_ne_zero (x - t)).hasFDerivAt.comp t
        ((hasFDerivAt_id (𝕜 := ℝ) t).const_sub x))
    simpa [φ,Function.comp_def] using congrArg (fun l : ℂ →L[ℝ] ℂ => l a) d.fderiv
  simp_rw [dφ, mul_neg, integral_neg, neg_inj] at e
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℝ
  rw [mollify, mollify, ← convolution_flip L, ← convolution_flip L,
    (hb.hasFDerivAt_convolution_right L.flip hi.locallyIntegrable cb x).fderiv,
    convolution_precompR_apply _ hi.locallyIntegrable (hb.fderiv ℝ)
      (cb.continuous_fderiv one_ne_zero), convolution_def, convolution_def]
  simp only [L,flip_apply,lsmul_apply,Complex.real_smul]
  simpa only [φ,B,mul_comm] using e

private def kernel (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨step n / 2, step n, half_pos (step_pos n), half_lt_self (step_pos n)⟩

private theorem kernel_limit : Tendsto (fun n => (kernel n).rOut) atTop (𝓝 0) :=
  step_limit.mono_right nhdsWithin_le_nhds

private theorem mollify_weak (cp : IsCompact s) (ck : IsCompact K) (sk : s ⊆ K)
    (sub : K ⊆ D) (hi : Integrable (K.indicator f)) (weak : IsWeakPartial D f a g)
    (hg : MemLp g 2 (volume.restrict K))
    (small : ∀ᶠ n in atTop, ∀ x ∈ s, Metric.ball x (kernel n).rOut ⊆ K)
    (h : ℂ → ℂ) (hh : MemLp h 2 (volume.restrict s)) :
    Tendsto (fun n => ∫ z in s, fderiv ℝ (mollify (kernel n) (K.indicator f)) z a * h z)
      atTop (𝓝 (∫ z in s, g z * h z)) := by
  let G := K.indicator g
  let u (n : ℕ) := mollify (kernel n) G
  have gi : Integrable G := extend_L1 ck hg
  have gl : MemLp G 2 (volume : Measure ℂ) :=
    (memLp_indicator_iff_restrict ck.measurableSet.nullMeasurableSet).mpr hg
  have gs := (square_iff gi.aestronglyMeasurable).mp gl
  have c (n : ℕ) : Continuous (u n) := (mollify_C1 (kernel n) gi).continuous
  have le : ∀ᶠ n in atTop, MemLp (u n) 2 (volume.restrict s) ∧
      (∫ z in s, ‖u n z‖ ^ 2) ≤ ∫ z, ‖G z‖ ^ 2 := by
    refine Eventually.of_forall fun n => ⟨?_, mollify_bound _ gi gs s⟩
    exact (square_iff (c n).aestronglyMeasurable).mpr
      (((c n).norm.pow 2).continuousOn.integrableOn_compact cp)
  have ratio : ∀ᶠ n in atTop, (kernel n).rOut ≤ 2 * (kernel n).rIn :=
    Eventually.of_forall fun n => by simp [kernel]; linarith
  have ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    kernel_limit ratio gi.locallyIntegrable
  have lim : ∀ᵐ z ∂volume.restrict s, Tendsto (fun n => u n z) atTop (𝓝 (g z)) := by
    filter_upwards [ae_restrict_mem cp.measurableSet,ae_restrict_of_ae ae] with z hz e
    rwa [← show G z = g z from indicator_of_mem (sk hz) _]
  apply ((weak_L2 (fun n => (c n).aestronglyMeasurable) lim le).2 h hh).congr'
  filter_upwards [small] with n hn
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem cp.measurableSet] with z hz
  exact congrArg (· * h z) (mollify_partial _ ck sub hi weak z (hn z hz)).symm

/-- On each compact subset a continuous Sobolev map admits smooth
approximations with uniformly convergent values and weakly convergent
first partial derivatives. -/
theorem Sobolev.approx (op : IsOpen D) (hf : Sobolev D f X Y) (cf : ContinuousOn f D)
    (cp : IsCompact s) (sub : s ⊆ D) :
    ∃ u : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ 1 (u n)) ∧ TendstoUniformlyOn u f atTop s ∧
    (∀ h : ℂ → ℂ, MemLp h 2 (volume.restrict s) →
      Tendsto (fun n => ∫ z in s, fderiv ℝ (u n) z 1 * h z) atTop (𝓝 (∫ z in s, X z * h z))) ∧
    (∀ h : ℂ → ℂ, MemLp h 2 (volume.restrict s) →
      Tendsto (fun n => ∫ z in s, fderiv ℝ (u n) z Complex.I * h z)
        atTop (𝓝 (∫ z in s, Y z * h z))) := by
  obtain ⟨r,hr,inc⟩ := cp.exists_cthickening_subset_open op sub
  let K := cthickening r s
  have ck : IsCompact K := cp.cthickening
  have sk : s ⊆ K := self_subset_cthickening _
  have hi := extend_L1 ck (hf.value K ck inc)
  have small : ∀ᶠ n in atTop, ∀ x ∈ s, Metric.ball x (kernel n).rOut ⊆ K := by
    filter_upwards [kernel_limit.eventually (gt_mem_nhds hr)] with n hn
    intro x hx y hy
    exact mem_cthickening_of_dist_le y x r s hx ((mem_ball.mp hy).trans hn).le
  refine ⟨fun n => mollify (kernel n) (K.indicator f), fun n => mollify_C1 _ hi, ?_,
    mollify_weak cp ck sk inc hi hf.weakX (hf.dx K ck inc) small,
    mollify_weak cp ck sk inc hi hf.weakY (hf.dy K ck inc) small⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨δ,hd,osc⟩ :=
    Metric.uniformContinuousOn_iff.mp (ck.uniformContinuousOn_of_continuous (cf.mono inc)) _
      (half_pos he)
  filter_upwards [small,kernel_limit.eventually (gt_mem_nhds hd)] with n hn nd
  intro x hx
  rw [dist_comm, ← show K.indicator f x = f x from indicator_of_mem (sk hx) _]
  refine lt_of_le_of_lt (ContDiffBump.dist_normed_convolution_le (φ := kernel n)
    hi.aestronglyMeasurable ?_) (half_lt_self he)
  intro y hy
  have yn := hn x hx hy
  rw [indicator_of_mem yn, indicator_of_mem (sk hx)]
  exact (osc y yn x (sk hx) ((mem_ball.mp hy).trans nd)).le


/-- The integral of a nonnegative energy is lower semicontinuous under
almost-everywhere convergence with an eventual common energy bound. -/
private theorem energy_le_of_ae_limit {ν : Measure ℂ} {u : ℕ → ℂ → ℝ}
    {v : ℂ → ℝ} {C : ℝ} (meas : ∀ n, AEStronglyMeasurable (u n) ν)
    (lim : ∀ᵐ z ∂ν, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (bound : ∀ᶠ n in atTop, Integrable (u n) ν ∧
      (∀ᵐ z ∂ν, 0 ≤ u n z) ∧ (∫ z, u n z ∂ν) ≤ C)
    (hv : Integrable v ν) (nonneg : ∀ᵐ z ∂ν, 0 ≤ v z) :
    (∫ z, v z ∂ν) ≤ C := by
  have cn : 0 ≤ C := by
    obtain ⟨n,hn,hp,hc⟩ := bound.exists
    exact (integral_nonneg_of_ae hp).trans hc
  have e : (∫⁻ z, ENNReal.ofReal (v z) ∂ν) ≤ ENNReal.ofReal C := by
    refine le_trans ?_ ((lintegral_liminf_le'
      (u := atTop) (fun n => (meas n).aemeasurable.ennreal_ofReal)).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [lim] with z hz
      exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz).liminf_eq.symm.le)
    · refine liminf_le_of_le (h := ?_)
      intro b hb
      obtain ⟨n,⟨hi,hp,hc⟩,hn⟩ := (bound.and hb).exists
      apply hn.trans
      rw [← ofReal_integral_eq_lintegral_ofReal hi hp]
      exact ENNReal.ofReal_le_ofReal hc
  rw [← ofReal_integral_eq_lintegral_ofReal hv nonneg] at e
  exact (ENNReal.ofReal_le_ofReal_iff cn).mp e

/-- Uniform convergence of the values on a compact neighborhood implies
convergence of the weak partials tested against a fixed mollifying
kernel. No convergence of the partials themselves is assumed. -/
private theorem mollified_partial_tendsto (op : IsOpen D) (b : ContDiffBump (0 : ℂ))
    (cp : IsCompact K) (sub : K ⊆ D)
    {F Xn : ℕ → ℂ → ℂ} {f X : ℂ → ℂ}
    (cf : ContinuousOn f K)
    (cF : ∀ᶠ n in atTop, ContinuousOn (F n) K ∧ IsWeakPartial D (F n) a (Xn n))
    (hf : IsWeakPartial D f a X)
    (lim : TendstoUniformlyOn F f atTop K)
    (x : ℂ) (ball : Metric.ball x b.rOut ⊆ K) :
    Tendsto (fun n => mollify b (K.indicator (Xn n)) x) atTop
      (𝓝 (mollify b (K.indicator X) x)) := by
  let B := b.normed volume
  let φ (t : ℂ) : ℂ := B (x - t)
  have cb : ContDiff ℝ 1 B := b.contDiff_normed (n := 1)
  have cφ : ContDiff ℝ 1 φ :=
    Complex.ofRealCLM.contDiff.comp (cb.comp (contDiff_const.sub contDiff_id))
  have ss : Function.support φ ⊆ K := by
    intro t ht
    apply ball
    have hx : x - t ∈ Function.support B := fun h => ht (by simp [φ,h])
    rw [show Function.support B = Metric.ball 0 b.rOut from b.support_normed_eq] at hx
    simpa only [Metric.mem_ball,dist_zero_right,dist_eq_norm_sub' t x] using hx
  have ts : tsupport φ ⊆ K := closure_minimal ss cp.isClosed
  have supportφ := HasCompactSupport.of_support_subset_isCompact cp ss
  have test {u v : ℂ → ℂ} (w : IsWeakPartial D u a v) :
      mollify b (K.indicator v) x = -(∫ t in K, u t * fderiv ℝ φ t a) := by
    have e := w φ cφ supportφ (ts.trans sub)
    have eq (h : ℂ → ℂ) (off : ∀ t ∉ K, h t = 0) :
        (∫ t in D, u t * h t) = ∫ t in K, u t * h t := by
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        op.measurableSet sub (fun t ht => by rw [off t ht.2,mul_zero])
    have offφ (t : ℂ) (ht : t ∉ K) : φ t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => ht (ts h))
    have offd (t : ℂ) (ht : t ∉ K) : fderiv ℝ φ t a = 0 := by
      simp [fderiv_of_notMem_tsupport ℝ (fun h => ht (ts h))]
    rw [eq _ offd] at e
    have rhs := extend_pair sub (f := v) (g := φ) offφ
    rw [rhs] at e
    have eqconv : mollify b (K.indicator v) x = ∫ t, K.indicator v t * φ t := by
      rw [mollify,← convolution_flip (lsmul ℝ ℝ),convolution_def]
      simp only [flip_apply,lsmul_apply,Complex.real_smul,φ,B,mul_comm]
    rw [eqconv,← neg_inj,e]
    simp
  have cv : Continuous (fun t => fderiv ℝ φ t a) :=
    (cφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M,bM⟩ := cp.exists_bound_of_continuousOn cf
  obtain ⟨N,bN⟩ := cp.exists_bound_of_continuousOn cv.continuousOn
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact cp.measure_lt_top⟩
  have l : Tendsto (fun n => ∫ t in K, F n t * fderiv ℝ φ t a) atTop
      (𝓝 (∫ t in K, f t * fderiv ℝ φ t a)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact cF.mono fun n hn => (hn.1.mul cv.continuousOn).aestronglyMeasurable cp.measurableSet
    · refine ⟨(max M 0+1)*max N 0,?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim 1 one_pos] with n hn
      filter_upwards [ae_restrict_mem cp.measurableSet] with t ht
      rw [norm_mul]
      apply mul_le_mul _ ((bN t ht).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      have h := hn t ht
      rw [dist_eq_norm] at h
      rw [norm_sub_rev] at h
      have e := norm_add_le (F n t - f t) (f t)
      rw [sub_add_cancel] at e
      linarith [bM t ht,le_max_left M (0:ℝ)]
    · filter_upwards [ae_restrict_mem cp.measurableSet] with t ht
      exact (lim.tendsto_at ht).mul_const _
  rw [test hf]
  exact l.neg.congr' (cF.mono fun n hn => (test hn.2).symm)


/-- Local lower semicontinuity of the full Dirichlet energy for
continuous Sobolev maps. The compact set s lies in a compact
neighborhood K; the right hand side controls the original energy on K.
Two applications of Fatou and the unit-mass mollifier estimate avoid
assuming strong or a.e. convergence of the derivatives. -/
theorem Sobolev.energy_le_of_uniformOn {F Xn Yn : ℕ → ℂ → ℂ}
    (op : IsOpen D) (hs : IsCompact s) (ck : IsCompact K) (sub : K ⊆ D)
    {r : ℝ} (rp : 0 < r) (inc : cthickening r s ⊆ K)
    (hf : Sobolev D f X Y) (cf : ContinuousOn f D)
    (seq : ∀ n, Sobolev D (F n) (Xn n) (Yn n))
    (cF : ∀ n, ContinuousOn (F n) D)
    (lim : TendstoUniformlyOn F f atTop K) {C : ℝ}
    (bd : ∀ᶠ n in atTop, (∫ z in K, ‖Xn n z‖^2 + ‖Yn n z‖^2) ≤ C) :
    (∫ z in s, ‖X z‖^2 + ‖Y z‖^2) ≤ C := by
  have sk : s ⊆ K := (self_subset_cthickening s).trans inc
  let gx := K.indicator X
  let gy := K.indicator Y
  let ux (n : ℕ) := K.indicator (Xn n)
  let uy (n : ℕ) := K.indicator (Yn n)
  have gx2 : MemLp gx 2 (volume : Measure ℂ) :=
    (memLp_indicator_iff_restrict ck.measurableSet.nullMeasurableSet).mpr (hf.dx K ck sub)
  have gy2 : MemLp gy 2 (volume : Measure ℂ) :=
    (memLp_indicator_iff_restrict ck.measurableSet.nullMeasurableSet).mpr (hf.dy K ck sub)
  have gxi : Integrable gx := extend_L1 ck (hf.dx K ck sub)
  have gyi : Integrable gy := extend_L1 ck (hf.dy K ck sub)
  have uxi (n : ℕ) : Integrable (ux n) := extend_L1 ck ((seq n).dx K ck sub)
  have uyi (n : ℕ) : Integrable (uy n) := extend_L1 ck ((seq n).dy K ck sub)
  have ux2 (n : ℕ) : MemLp (ux n) 2 (volume : Measure ℂ) :=
    (memLp_indicator_iff_restrict ck.measurableSet.nullMeasurableSet).mpr ((seq n).dx K ck sub)
  have uy2 (n : ℕ) : MemLp (uy n) 2 (volume : Measure ℂ) :=
    (memLp_indicator_iff_restrict ck.measurableSet.nullMeasurableSet).mpr ((seq n).dy K ck sub)
  have ix (n : ℕ) := (square_iff (uxi n).aestronglyMeasurable).mp (ux2 n)
  have iy (n : ℕ) := (square_iff (uyi n).aestronglyMeasurable).mp (uy2 n)
  let E (u v : ℂ → ℂ) (z : ℂ) := ‖u z‖^2 + ‖v z‖^2
  have nn (u v : ℂ → ℂ) (z : ℂ) : 0 ≤ E u v z := by dsimp [E]; positivity
  have cs (u v : ℂ → ℂ) (cu : Continuous u) (cv : Continuous v) :
      Continuous (E u v) := (cu.norm.pow 2).add (cv.norm.pow 2)
  have sm : ∀ᶠ m in atTop, ∀ z ∈ s, ball z (kernel m).rOut ⊆ K := by
    filter_upwards [kernel_limit.eventually (gt_mem_nhds rp)] with m hm
    intro z hz w hw
    exact inc (mem_cthickening_of_dist_le w z r s hz ((mem_ball.mp hw).trans hm).le)
  have energy (b : ContDiffBump (0:ℂ)) (small : ∀ z ∈ s, ball z b.rOut ⊆ K) :
      (∫ z in s, E (mollify b gx) (mollify b gy) z) ≤ C := by
    have cont (n : ℕ) : Continuous (E (mollify b (ux n)) (mollify b (uy n))) :=
      cs _ _ (mollify_C1 b (uxi n)).continuous (mollify_C1 b (uyi n)).continuous
    have cm : Continuous (E (mollify b gx) (mollify b gy)) :=
      cs _ _ (mollify_C1 b gxi).continuous (mollify_C1 b gyi).continuous
    apply energy_le_of_ae_limit (u := fun n => E (mollify b (ux n)) (mollify b (uy n)))
      (fun n => (cont n).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem hs.measurableSet] with z hz
      have lx := mollified_partial_tendsto op b ck sub (cf.mono sub)
        (Eventually.of_forall fun n => ⟨(cF n).mono sub,(seq n).weakX⟩)
        hf.weakX lim z (small z hz)
      have ly := mollified_partial_tendsto op b ck sub (cf.mono sub)
        (Eventually.of_forall fun n => ⟨(cF n).mono sub,(seq n).weakY⟩)
        hf.weakY lim z (small z hz)
      exact (lx.norm.pow 2).add (ly.norm.pow 2)
    · filter_upwards [bd] with n hn
      refine ⟨(cont n).continuousOn.integrableOn_compact hs,Eventually.of_forall (nn _ _),?_⟩
      change (∫ z in s, ‖mollify b (ux n) z‖^2 + ‖mollify b (uy n) z‖^2) ≤ C
      have i1 : IntegrableOn (fun z => ‖mollify b (ux n) z‖ ^ 2) s :=
        ((mollify_C1 b (uxi n)).continuous.norm.pow 2).continuousOn.integrableOn_compact hs
      have i2 : IntegrableOn (fun z => ‖mollify b (uy n) z‖ ^ 2) s :=
        ((mollify_C1 b (uyi n)).continuous.norm.pow 2).continuousOn.integrableOn_compact hs
      rw [integral_add i1 i2]
      refine (add_le_add (mollify_bound b (uxi n) (ix n) s)
        (mollify_bound b (uyi n) (iy n) s)).trans ?_
      rw [← integral_add (ix n) (iy n)]
      have eq : (fun z => ‖ux n z‖^2 + ‖uy n z‖^2) =
          K.indicator (fun z => ‖Xn n z‖^2 + ‖Yn n z‖^2) := by
        funext z
        by_cases h : z ∈ K <;> simp [ux,uy,h]
      rw [eq,integral_indicator ck.measurableSet]
      exact hn
    · exact cm.continuousOn.integrableOn_compact hs
    · exact Eventually.of_forall (nn _ _)
  have ratio : ∀ᶠ n in atTop, (kernel n).rOut ≤ 2 * (kernel n).rIn :=
    Eventually.of_forall fun n => by simp [kernel]; linarith
  have ax := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    kernel_limit ratio gxi.locallyIntegrable
  have ay := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    kernel_limit ratio gyi.locallyIntegrable
  apply energy_le_of_ae_limit (u := fun m => E (mollify (kernel m) gx) (mollify (kernel m) gy))
  · exact fun m => (cs _ _ (mollify_C1 _ gxi).continuous (mollify_C1 _ gyi).continuous).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hs.measurableSet,ae_restrict_of_ae ax,ae_restrict_of_ae ay] with z hz hx hy
    have hx' : Tendsto (fun m => mollify (kernel m) gx z) atTop (𝓝 (X z)) := by
      simpa only [gx,mollify,indicator_of_mem (sk hz)] using hx
    have hy' : Tendsto (fun m => mollify (kernel m) gy z) atTop (𝓝 (Y z)) := by
      simpa only [gy,mollify,indicator_of_mem (sk hz)] using hy
    exact (hx'.norm.pow 2).add (hy'.norm.pow 2)
  · filter_upwards [sm] with m hm
    exact ⟨(cs _ _ (mollify_C1 _ gxi).continuous (mollify_C1 _ gyi).continuous).continuousOn.integrableOn_compact hs,
      Eventually.of_forall (nn _ _),energy _ hm⟩
  · exact ((square_iff (hf.dx s hs (sk.trans sub)).aestronglyMeasurable).mp
      (hf.dx s hs (sk.trans sub))).add ((square_iff (hf.dy s hs (sk.trans sub)).aestronglyMeasurable).mp
        (hf.dy s hs (sk.trans sub)))
  · exact Eventually.of_forall (nn _ _)

end Surface.Weyl
end
