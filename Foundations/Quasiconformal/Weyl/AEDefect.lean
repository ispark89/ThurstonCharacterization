/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.InverseRing

@[expose] public section
/-! # Vanishing distributional Beltrami error on compact sets -/
open MeasureTheory Complex Filter Topology Set
noncomputable section
namespace Surface.Weyl
open Beltrami

private theorem det_eq (T : ℂ →L[ℝ] ℂ) : T.det = jac T := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, jac]
  ring

private theorem mass {u : ℂ → ℂ} (h : Admissible univ u) (i : Function.Injective u)
    {s : Set ℂ} (cp : IsCompact s) :
    (∫ z in s, |jac (fderiv ℝ u z)|) ≤ volume.real (u '' s) := by
  let e := s ∩ {z | DifferentiableAt ℝ u z}
  have m := cp.measurableSet.inter (measurableSet_of_differentiableAt ℝ u)
  have eq : s =ᵐ[volume] e := by
    filter_upwards [h.2.1] with z hz
    exact ⟨fun t => ⟨t,hz trivial⟩,fun t => t.1⟩
  have df : ∀ z ∈ e, HasFDerivWithinAt u (fderiv ℝ u z) e z :=
    fun z hz => (show DifferentiableAt ℝ u z from hz.2).hasFDerivAt.hasFDerivWithinAt
  have a := integral_image_eq_integral_abs_det_fderiv_smul volume m df i.injOn (fun _ => (1:ℝ))
  simp only [smul_eq_mul,mul_one,det_eq,setIntegral_const] at a
  rw [setIntegral_congr_set eq,← a]
  exact measureReal_mono (image_mono inter_subset_left)
    (cp.image (continuousOn_univ.mp h.1)).measure_lt_top.ne

private def ratio (u : ℂ → ℂ) (z : ℂ) :=
  ‖dbar (fderiv ℝ u z)‖ / ‖dz (fderiv ℝ u z)‖

private theorem estimate (L : ℂ →L[ℝ] ℂ) (w : ℂ) {δ k : ℝ} (dp : 0 < δ)
    (kp : 0 ≤ k) (kl : k < 1) (h : ‖dbar L‖ ≤ k * ‖dz L‖) :
    ‖(L 1 + I * L I) * w‖ ≤ δ⁻¹ * ((‖dbar L‖ / ‖dz L‖)^2 * ‖w‖^2) +
      (δ/(1-k^2))*|jac L| := by
  let r := ‖dbar L‖ / ‖dz L‖
  have eq : r * ‖dz L‖ = ‖dbar L‖ := by
    by_cases e : ‖dz L‖ = 0
    · rw [e,mul_zero] at h
      rw [e,mul_zero]
      exact le_antisymm (norm_nonneg _) h
    exact div_mul_cancel₀ _ e
  have j : 0 < 1-k^2 := by nlinarith
  have jm : δ * ‖dz L‖^2 ≤ (δ/(1-k^2))*|jac L| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ j,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ dp.le
    apply le_trans _ (le_abs_self _)
    rw [jac_eq]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  rw [show L 1 + I * L I = 2 * dbar L by unfold dbar; ring,norm_mul,norm_mul,norm_ofNat]
  change 2 * ‖dbar L‖ * ‖w‖ ≤ δ⁻¹ * (r^2 * ‖w‖^2) + _
  apply le_trans _ (add_le_add le_rfl jm)
  rw [← eq,← sub_le_iff_le_add,inv_mul_eq_div,le_div_iff₀ dp]
  nlinarith [sq_nonneg (r * ‖w‖ - δ * ‖dz L‖)]

variable {u : ℕ → ℂ → ℂ} {k : ℝ}
private theorem weak_error (kp : 0 ≤ k) (kl : k < 1)
    (ad : ∀ n, Admissible univ (u n)) (inj : ∀ n, Function.Injective (u n))
    (bd : ∀ n, ∀ᵐ z : ℂ, ‖dbar (fderiv ℝ (u n) z)‖ ≤ k * ‖dz (fderiv ℝ (u n) z)‖)
    (lim : ∀ᵐ z : ℂ, Tendsto (fun n => ratio (u n) z) atTop (𝓝 0))
    (φ : ℂ → ℂ) (c : Continuous φ) (cp : HasCompactSupport φ)
    {B : Set ℂ} (cb : IsCompact B) (sub : ∀ n, MapsTo (u n) (tsupport φ) B) :
    Tendsto (fun n => ∫ z, barD (u n) z * φ z) atTop (𝓝 0) := by
  let s := tsupport φ
  let ν := volume.restrict s
  have cs : IsCompact s := cp
  let r := fun n z => ratio (u n) z ^ 2 * ‖φ z‖^2
  have m (n : ℕ) : AEStronglyMeasurable (r n) ν := by
    have a := measurable_fderiv_apply_const ℝ (u n) 1
    have b := measurable_fderiv_apply_const ℝ (u n) I
    apply Measurable.aestronglyMeasurable
    unfold r ratio dbar dz
    have := c.measurable
    fun_prop
  have bi : Integrable (fun z => ‖φ z‖^2) ν := (c.norm.pow 2).continuousOn.integrableOn_compact cs
  have rb (n) : ∀ᵐ z ∂ν, ‖r n z‖ ≤ ‖φ z‖^2 := by
    filter_upwards [ae_restrict_of_ae (bd n)] with z bz
    have d : ratio (u n) z ≤ 1 := by
      unfold ratio
      rcases (norm_nonneg (dz (fderiv ℝ (u n) z))).eq_or_lt with e|p
      · rw [← e,div_zero]; norm_num
      exact (div_le_iff₀ p).mpr (bz.trans (mul_le_mul_of_nonneg_right kl.le p.le))
    have a : 0 ≤ ratio (u n) z := by unfold ratio; positivity
    rw [Real.norm_of_nonneg (show 0 ≤ r n z by unfold r; positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have R : Tendsto (fun n => ∫ z, r n z ∂ν) atTop (𝓝 0) := by
    have e : ∀ᵐ z ∂ν, Tendsto (fun n => r n z) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_of_ae lim] with z h
      simpa using (h.pow 2).mul_const (‖φ z‖ ^ 2)
    simpa using tendsto_integral_of_dominated_convergence _ m bi rb (f := fun _ => 0) e
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have pos : 0 < 1-k^2 := by nlinarith
  obtain ⟨a,ap,small⟩ := exists_pos_mul_lt (half_pos he) (volume.real B)
  rw [mul_comm] at small
  let δ := a*(1-k^2)
  have dp : 0 < δ := mul_pos ap pos
  have t : Tendsto (fun n => δ⁻¹ * ∫ z, r n z ∂ν) atTop (𝓝 0) := by
    simpa using R.const_mul δ⁻¹
  filter_upwards [t.eventually (gt_mem_nhds (half_pos he))] with n hn
  have ri := bi.mono' (m n) (rb n)
  have ji := ((locallyIntegrableOn_iff isOpen_univ.isLocallyClosed).mp
    ((ad n).jac_integrable isOpen_univ) _ (subset_univ _) cs).abs
  rw [dist_zero_right,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := s) (fun z hz => by simp [show φ z = 0 from image_eq_zero_of_notMem_tsupport hz])]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le ((ri.const_mul δ⁻¹).add (ji.const_mul a)) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add (ri.const_mul _) (ji.const_mul _),integral_const_mul,integral_const_mul]
    have l := (mass (ad n) (inj n) cs).trans (measureReal_mono
      (sub n).image_subset cb.measure_lt_top.ne)
    exact (add_lt_add hn ((mul_le_mul_of_nonneg_left l ap.le).trans_lt small)).trans_eq
      (add_halves ε)
  · filter_upwards [ae_restrict_of_ae (bd n)] with z hz
    have h := estimate _ (φ z) dp kp kl hz
    rw [show δ / (1-k^2) = a from mul_div_cancel_right₀ _ pos.ne'] at h
    exact h

/-- A locally bounded convergent family of embeddings with a common
dilatation bound and relative dilatation tending to zero has a
holomorphic limit. -/
theorem holomorphic_limit {v : ℂ → ℂ} (kp : 0 ≤ k) (kl : k < 1)
    (ad : ∀ n, Admissible univ (u n)) (inj : ∀ n, Function.Injective (u n))
    (bd : ∀ n, ∀ᵐ z : ℂ, ‖dbar (fderiv ℝ (u n) z)‖ ≤ k * ‖dz (fderiv ℝ (u n) z)‖)
    (lim : ∀ᵐ z : ℂ, Tendsto (fun n => ‖dbar (fderiv ℝ (u n) z)‖ /
      ‖dz (fderiv ℝ (u n) z)‖) atTop (𝓝 0))
    (b : ∀ s : Set ℂ, IsCompact s → ∃ B : Set ℂ, IsCompact B ∧ ∀ n, MapsTo (u n) s B)
    (cv : Continuous v) (pt : ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (v z))) :
    Differentiable ℂ v := by
  suffices ∀ z ∈ (univ : Set ℂ), DifferentiableAt ℂ v z from fun z => this z trivial
  apply holomorphic_of_weak_CR isOpen_univ cv.continuousOn
  intro φ d cp sub
  obtain ⟨B,cb,m⟩ := b _ cp.isCompact
  obtain ⟨L,hL⟩ := cb.exists_bound_of_continuousOn (continuous_id (X := ℂ)).continuousOn
  have cd := barD_continuous d
  have co : HasCompactSupport (barD φ) := cp.isCompact.of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun z hz => by
      by_contra a
      exact hz (barD_off a)) (isClosed_tsupport φ))
  have lhs := tendsto_integral_of_dominated_convergence (μ := volume) (fun z => L * ‖barD φ z‖)
    (fun n => ((continuousOn_univ.mp (ad n).1).mul cd).aestronglyMeasurable)
    ((cd.integrable_of_hasCompactSupport co).norm.const_mul L)
    (fun n => Eventually.of_forall (fun z => by
      simp only [Pi.mul_apply,norm_mul]
      by_cases e : z ∈ tsupport φ
      · exact mul_le_mul_of_nonneg_right (hL _ (m n e)) (norm_nonneg _)
      · simp [barD_off e]))
    (f := fun z => v z * barD φ z) (Eventually.of_forall fun z => (pt z).mul_const _)
  have rhs := (weak_error kp kl ad inj bd lim φ d.continuous cp cb m).neg
  rw [neg_zero] at rhs
  exact tendsto_nhds_unique lhs (rhs.congr' (Eventually.of_forall fun n => by
    simpa using ((ad n).ibp isOpen_univ φ d cp sub).symm))

end Surface.Weyl
end
