/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # Weyl's lemma for continuous densities against a measure

If both a positive measure of full local support and its product by a
continuous function satisfy the weak Cauchy–Riemann equation, the function
is holomorphic. Both convolutions are holomorphic. Dividing them removes
the need for a lower density estimate on the measure.
-/
noncomputable section
open Filter Topology Metric Set Complex MeasureTheory
namespace Surface.Weyl


/-- Twice the Wirtinger derivative with respect to the conjugate variable. -/
def barD (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ φ z 1 + I * fderiv ℝ φ z I

variable {U k : Set ℂ} {w : ℂ → ℂ} {ν : Measure ℂ} [IsFiniteMeasureOnCompacts ν]

private theorem smooth_test (hk : IsCompact k) (ku : k ⊆ U)
    (cw : ContinuousOn w k) (hw : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∫ z, w z * barD φ z ∂ν) = 0)
    {K : ℂ → ℂ} (hK : ContDiff ℝ 1 K) (y : ℂ)
    (supp : Function.support (fun z => K (z-y)) ⊆ k) :
    DifferentiableAt ℂ (fun x => ∫ z in k, w z * K (z-x) ∂ν) y := by
  let F (x z : ℂ) := w z * K (z - x)
  let D (x z : ℂ) := w z • (-fderiv ℝ K (z-x))
  have df (x z : ℂ) : HasFDerivAt (fun a => F a z) (D x z) x := by
    have h := ((hK.differentiable one_ne_zero (z-x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub z)).const_mul (w z)
    simpa [F,D,Function.comp_def] using h
  have eq (x z : ℂ) : fderiv ℝ (fun a => F a z) x = D x z := (df x z).fderiv
  have dK := hK.continuous_fderiv one_ne_zero
  have cw' : ContinuousOn (fun p : ℂ × ℂ => w p.2) (univ ×ˢ k) :=
    cw.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have cd : ContinuousOn (fun p : ℂ × ℂ => D p.1 p.2) (univ ×ˢ k) :=
    cw'.smul (dK.comp (continuous_snd.sub continuous_fst)).neg.continuousOn
  have di : Integrable (D y) (ν.restrict k) := by
    exact (cw.smul (dK.comp (continuous_id.sub continuous_const)).neg.continuousOn).integrableOn_compact hk
  have h : HasFDerivAt (fun x => ∫ z in k, F x z ∂ν) (∫ z in k, D y z ∂ν) y := by
    have h' := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (F := F)
      (univ_mem : univ ∈ 𝓝 y) hk hk.measurableSet (hk.measure_ne_top (μ := ν)) Subset.rfl
      (cw'.mul (hK.continuous.comp (continuous_snd.sub continuous_fst)).continuousOn)
      (fun z _ x _ => (df x z).differentiableAt.differentiableWithinAt)
      (by simp_rw [eq]; exact cd)
    simpa only [eq] using h'
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨h.differentiableAt, ?_⟩
  change fderiv ℝ (fun x => ∫ z in k, F x z ∂ν) y I =
      I • fderiv ℝ (fun x => ∫ z in k, F x z ∂ν) y 1
  rw [h.fderiv, ContinuousLinearMap.integral_apply di, ContinuousLinearMap.integral_apply di,
    smul_eq_mul, ← integral_const_mul]
  let φ (z : ℂ) := K (z-y)
  have sub : tsupport φ ⊆ k := closure_minimal supp hk.isClosed
  have zero := hw φ (hK.comp (contDiff_id.sub contDiff_const))
    (HasCompactSupport.of_support_subset_isCompact hk supp) (sub.trans ku)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := k) (by
    intro z hz
    simp [barD, fderiv_of_notMem_tsupport ℝ (mt (@sub z) hz)])] at zero
  have int (e : ℂ) : Integrable (fun z => D y z e) (ν.restrict k) := di.apply_continuousLinearMap e
  rw [← sub_eq_zero, ← integral_sub (int I) ((int 1).const_mul I), ← mul_zero I,
    ← zero, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have dφ : fderiv ℝ φ z = fderiv ℝ K (z-y) := by
    simpa [φ,Function.comp_def] using ((hK.differentiable one_ne_zero (z-y)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y)).fderiv
  simp [D,barD,dφ]
  linear_combination -(w z * fderiv ℝ K (z - y) I) * Complex.I_sq

def smooth (ν : Measure ℂ) (k : Set ℂ) (w : ℂ → ℂ)
    (b : ContDiffBump (0 : ℂ)) (y : ℂ) : ℂ :=
  ∫ z in k, w z * (b (z-y) : ℂ) ∂ν

theorem smooth_one (ν : Measure ℂ) (k : Set ℂ)
    (b : ContDiffBump (0 : ℂ)) (y : ℂ) :
    smooth ν k 1 b y = ((∫ z in k, b (z-y) ∂ν : ℝ) : ℂ) := by
  simp only [smooth,Pi.one_apply,one_mul,integral_complex_ofReal]

private theorem smooth_pos (hk : IsCompact k) (b : ContDiffBump (0 : ℂ)) {y : ℂ}
    (sub : ball y b.rOut ⊆ k) (pos : 0 < ν (ball y b.rOut)) :
    0 < ∫ z in k, b (z-y) ∂ν := by
  have hi : Integrable (fun z => b (z-y)) (ν.restrict k) :=
    (b.continuous.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact hk
  rw [integral_pos_iff_support_of_nonneg (fun z => b.nonneg) hi]
  apply lt_of_lt_of_le (b := ν.restrict k (ball y b.rOut))
  · rwa [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr sub]
  apply measure_mono
  intro z hz
  apply ne_of_gt
  apply b.pos_of_mem_ball
  simpa [dist_eq_norm] using hz

theorem smooth_diff (hk : IsCompact k) (ku : k ⊆ U)
    (cw : ContinuousOn w k) (hw : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∫ z, w z * barD φ z ∂ν) = 0)
    (b : ContDiffBump (0 : ℂ)) {y : ℂ} (sub : ball y b.rOut ⊆ k) :
    DifferentiableAt ℂ (smooth ν k w b) y := by
  have hb : ContDiff ℝ 1 (fun a : ℂ => (b a : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff (n := 1))
  apply smooth_test hk ku cw hw hb y
  intro z hz
  apply sub
  by_contra h
  have le : b.rOut ≤ dist (z-y) 0 := by
    simpa [dist_eq_norm] using le_of_not_gt (show ¬dist z y < b.rOut from h)
  exact hz (by simp [b.zero_of_le_dist le])

private theorem smooth_approx (hk : IsCompact k) (cw : ContinuousOn w k)
    (b : ContDiffBump (0 : ℂ)) {y : ℂ}
    (sub : ball y b.rOut ⊆ k) (pos : 0 < ν (ball y b.rOut))
    {ε : ℝ} (small : ∀ z ∈ ball y b.rOut, dist (w y) (w z) ≤ ε) :
    dist (w y) (smooth ν k w b y / smooth ν k 1 b y) ≤ ε := by
  let a (z : ℂ) := b (z-y)
  have pn := smooth_pos hk b sub pos
  have ca : Continuous a := b.continuous.comp (continuous_id.sub continuous_const)
  have cc : Continuous (fun z => (a z : ℂ)) := continuous_ofReal.comp ca
  have hi : Integrable (fun z => (w y : ℂ) * (a z : ℂ)) (ν.restrict k) :=
    (continuous_const.mul cc).continuousOn.integrableOn_compact hk
  have hj : Integrable (fun z => w z * (a z : ℂ)) (ν.restrict k) :=
    (cw.mul cc.continuousOn).integrableOn_compact hk
  have h : 0 < ∫ z in k, a z ∂ν := pn
  rw [dist_eq_norm, smooth_one]
  change ‖w y - (∫ z in k, w z * ↑(a z) ∂ν) / ↑(∫ z in k, a z ∂ν)‖ ≤ ε
  have div_sub (p q d : ℂ) (ne : d ≠ 0) : p - q / d = (p*d - q) / d := by
    rw [sub_div, mul_div_cancel_right₀ p ne]
  rw [div_sub _ _ _ (ofReal_ne_zero.mpr h.ne'), norm_div, norm_real,
    Real.norm_eq_abs, abs_of_pos h, div_le_iff₀ h, ← integral_complex_ofReal,
    ← integral_const_mul, ← integral_sub hi hj, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (hi.sub hj).norm ((ca.continuousOn.integrableOn_compact hk).const_mul ε) ?_
  intro z
  by_cases hz : z ∈ ball y b.rOut
  · have ha : 0 ≤ a z := b.nonneg
    have he := small z hz
    rw [dist_eq_norm] at he
    dsimp only
    rw [← sub_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right he ha
  · have le : b.rOut ≤ dist (z-y) 0 := by
      simpa [dist_eq_norm] using le_of_not_gt (show ¬dist z y < b.rOut from hz)
    simp [a,b.zero_of_le_dist le]

/-- A weak Cauchy–Riemann equation relative to a measure of full local support.
The unweighted equation is also imposed on the measure itself. -/
theorem holomorphic_of_tests {U : Set ℂ} (op : IsOpen U) (ν : Measure ℂ) [IsFiniteMeasureOnCompacts ν]
    (pos : ∀ x ∈ U, ∀ r : ℝ, 0 < r → 0 < ν (ball x r)) {w : ℂ → ℂ} (cw : ContinuousOn w U)
    (h1 : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, barD φ z ∂ν) = 0)
    (hw : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, w z * barD φ z ∂ν) = 0) :
    ∀ z ∈ U, DifferentiableAt ℂ w z := by
  intro x hx
  obtain ⟨R,hR,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  let k := closedBall x R
  let V := ball x (R/2)
  have vk : V ⊆ k := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hk : IsCompact k := isCompact_closedBall _ _
  have ck := cw.mono sub
  let b (r : ℝ) : ContDiffBump (0 : ℂ) :=
    if h : 0 < r then ⟨r/2,r,half_pos h,half_lt_self h⟩ else default
  have rb {r : ℝ} (h : 0 < r) : (b r).rOut = r := by simp [b,h]
  have small {r : ℝ} (h : 0 < r) (hr : r < R/2) {y : ℂ} (hy : y ∈ V) :
      ball y (b r).rOut ⊆ k := by
    intro z hz
    rw [rb h, mem_ball] at hz
    change dist y x < R/2 at hy
    exact mem_closedBall.mpr ((dist_triangle z y x).trans (by linarith))
  let f (r : ℝ) (y : ℂ) := smooth ν k w (b r) y / smooth ν k 1 (b r) y
  have hol : ∀ᶠ r in 𝓝[>] (0:ℝ), DifferentiableOn ℂ (f r) V := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hR))] with r r0 rR
    intro y hy
    have hsub := small r0 rR hy
    have hp := smooth_pos hk (b r) hsub (pos y (sub (vk hy)) _ (b r).rOut_pos)
    have h1' : ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ z, (1 : ℂ → ℂ) z * barD φ z ∂ν) = 0 := by simpa using h1
    have nd := smooth_diff hk sub ck hw (b r) hsub
    have dd := smooth_diff (w := 1) hk sub continuousOn_const h1' (b r) hsub
    exact (nd.div dd (by rw [smooth_one]; exact ofReal_ne_zero.mpr hp.ne')).differentiableWithinAt
  have tend : TendstoUniformlyOn f w (𝓝[>] (0:ℝ)) V := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨δ,hd,osc⟩ :=
      Metric.uniformContinuousOn_iff.mp (hk.uniformContinuousOn_of_continuous ck) _ (half_pos hε)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hR)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with r r0 rR rd
    intro y hy
    have hsub := small r0 rR hy
    refine lt_of_le_of_lt (smooth_approx hk ck (b r) hsub
      (pos y (sub (vk hy)) _ (b r).rOut_pos) ?_) (half_lt_self hε)
    intro z hz
    refine (osc y (vk hy) z (hsub hz) ?_).le
    rw [rb r0,mem_ball] at hz
    rw [dist_comm]
    exact hz.trans rd
  have hv : V ∈ 𝓝 x := ball_mem_nhds _ (half_pos hR)
  exact (tend.tendstoLocallyUniformlyOn.differentiableOn hol isOpen_ball).differentiableAt hv

end Surface.Weyl
end
