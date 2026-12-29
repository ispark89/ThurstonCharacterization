/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.InvD
public import Foundations.Quasiconformal.Weyl.SobolevPlane
public import Foundations.Quasiconformal.Weyl.WeylFactor

@[expose] public section
/-! # Local square integrability of the inverse differential -/
open Set Filter MeasureTheory Complex Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace Surface.Weyl
open Surface.Beltrami

variable {k : ℝ} {D : Set ℂ} {g f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ}

theorem invD_bound (bd : ‖dbar L‖ ≤ k * ‖dz L‖) :
    ‖(invD L 1 + I * invD L I)/2‖ ≤ k * ‖(invD L 1 - I * invD L I)/2‖ := by
  have e : (invD L 1 + I * invD L I)/2 = -dbar L / (jac L : ℂ) ∧
      (invD L 1 - I * invD L I)/2 = conj (dz L) / (jac L : ℂ) := by
    simp only [invD,map_one,mul_one,conj_I,← mul_div_assoc,← add_div,← sub_div]
    constructor <;> ring_nf <;> simp [I_sq] <;> ring
  rw [e.1,e.2,norm_div,norm_div,norm_neg,norm_conj,← mul_div_assoc]
  exact div_le_div_of_nonneg_right bd (norm_nonneg _)

theorem jac_zero (lt : k < 1) (bd : ‖dbar L‖ ≤ k * ‖dz L‖) (h : jac L = 0) : L = 0 := by
  by_cases eq : dz L = 0
  · rw [eq,norm_zero,mul_zero] at bd
    exact (jac_control (μ := 0) (by simp) (by simpa using norm_le_zero_iff.mp bd) |>.2 h)
  have s := bd.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr eq) lt)
  rw [jac_eq] at h
  nlinarith [norm_nonneg (dbar L)]

private theorem invD_sq (kn : 0 ≤ k) (lt : k < 1) (bd : ‖dbar L‖ ≤ k * ‖dz L‖)
    {a : ℂ} (ha : ‖a‖ = 1) :
    (jac L).toNNReal * ‖invD L a‖ ^ 2 ≤ (1+k)/(1-k) := by
  have hk : 0 < 1-k := by linarith
  rcases le_or_gt (jac L) 0 with j|j
  · rw [Real.toNNReal_of_nonpos j]
    simp only [NNReal.coe_zero,zero_mul]
    positivity
  have top : ‖conj (dz L) * a - dbar L * conj a‖ ≤ ‖dz L‖ + ‖dbar L‖ := by
    simpa only [norm_mul,norm_conj,ha,mul_one] using norm_sub_le (conj (dz L) * a) (dbar L * conj a)
  rw [Real.coe_toNNReal _ j.le,invD,norm_div,Complex.norm_real,Real.norm_of_nonneg j.le,
    div_pow,← mul_div_assoc,show jac L ^ 2 = jac L * jac L by ring,
    mul_div_mul_left _ _ j.ne',div_le_div_iff₀ j hk]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) top 2) hk.le).trans ?_
  rw [jac_eq]
  nlinarith [mul_le_mul_of_nonneg_right bd (add_nonneg (norm_nonneg (dz L)) (norm_nonneg (dbar L)))]

theorem invD_meas (g : ℂ → ℂ) (a : ℂ) : Measurable (fun z => invD (fderiv ℝ g z) a) := by
  have b := measurable_fderiv_apply_const ℝ g 1
  have c := measurable_fderiv_apply_const ℝ g I
  unfold invD dz dbar jac
  fun_prop

def jacMeasure (D : Set ℂ) (g : ℂ → ℂ) : Measure ℂ :=
  (volume.restrict D).withDensity (fun z => ENNReal.ofReal (jac (fderiv ℝ g z)))

theorem jac_meas_nn (g : ℂ → ℂ) : Measurable (fun z => (jac (fderiv ℝ g z)).toNNReal) := by
  have b := measurable_fderiv_apply_const ℝ g 1
  have c := measurable_fderiv_apply_const ℝ g I
  unfold jac
  fun_prop

theorem jac_map_meas (op : IsOpen D) (c : ContinuousOn g D) :
    AEMeasurable g (jacMeasure D g) :=
  (c.aemeasurable op.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)


theorem invD_local (op : IsOpen D) (c : ContinuousOn g D)
    (cf : ContinuousOn f (g '' D)) (inv : LeftInvOn f g D)
    (push : Measure.map g (jacMeasure D g) = volume.restrict (g '' D))
    (kn : 0 ≤ k) (lt : k < 1) (bd : ∀ᵐ z : ℂ, z ∈ D →
      ‖dbar (fderiv ℝ g z)‖ ≤ k * ‖dz (fderiv ℝ g z)‖) {a : ℂ} (ha : ‖a‖ = 1) :
    LocalL2 (g '' D) (fun y => invD (fderiv ℝ g (f y)) a) := by
  intro s cp ss
  let v (y : ℂ) := invD (fderiv ℝ g (f y)) a
  have m : AEStronglyMeasurable v (volume.restrict s) :=
    ((invD_meas g a).comp_aemeasurable ((cf.mono ss).aemeasurable cp.measurableSet)).aestronglyMeasurable
  apply (square_iff m).mpr
  rw [← Measure.restrict_restrict_of_subset ss]
  apply (integrable_indicator_iff cp.measurableSet).mp
  rw [← push]
  let F := s.indicator (fun y => ‖v y‖ ^ 2)
  have mf : AEStronglyMeasurable F (Measure.map g (jacMeasure D g)) := by
    unfold F
    rw [push, aestronglyMeasurable_indicator_iff cp.measurableSet,
      Measure.restrict_restrict_of_subset ss]
    exact m.norm.pow 2
  apply (integrable_map_measure mf (jac_map_meas op c)).mpr
  change Integrable (F ∘ g) ((volume.restrict D).withDensity
    (fun z => ↑((jac (fderiv ℝ g z)).toNNReal)))
  rw [integrable_withDensity_iff_integrable_smul (jac_meas_nn g)]
  have C := cp.image_of_continuousOn (cf.mono ss)
  have hi : Integrable ((f '' s).indicator (fun _ => (1+k)/(1-k))) (volume.restrict D) :=
    ((integrable_indicator_iff C.measurableSet).mpr
      (integrableOn_const C.measure_lt_top.ne)).integrableOn
  refine hi.mono' ?_ ?_
  · have ma := c.aemeasurable op.measurableSet (μ := volume)
    have mb : AEStronglyMeasurable (F ∘ g) (volume.restrict D) := by
      refine AEStronglyMeasurable.congr
        (((invD_meas g a).aestronglyMeasurable.norm.pow 2).indicator₀
          (ma.nullMeasurableSet_preimage cp.measurableSet)) ?_
      filter_upwards [ae_restrict_mem op.measurableSet] with z hz
      by_cases h : g z ∈ s
      · have h₁ : z ∈ g ⁻¹' s := h
        simp only [Pi.pow_apply,F,v,Function.comp_apply,indicator_of_mem h,indicator_of_mem h₁,inv hz]
      · have h₁ : z ∉ g ⁻¹' s := h
        simp only [F,v,Function.comp_apply,indicator_of_notMem h,indicator_of_notMem h₁]
    exact (jac_meas_nn g).aestronglyMeasurable.smul mb
  · filter_upwards [ae_restrict_of_ae bd,ae_restrict_mem op.measurableSet] with z hz zd
    change ‖(jac (fderiv ℝ g z)).toNNReal • F (g z)‖ ≤ _
    have hk : 0 < 1-k := by linarith
    by_cases h : g z ∈ s
    · have h' : z ∈ f '' s := ⟨g z,h,inv zd⟩
      simp only [F,v,indicator_of_mem h,indicator_of_mem h',inv zd,NNReal.smul_def,
        smul_eq_mul,Real.norm_of_nonneg (by positivity : 0 ≤
          ((jac (fderiv ℝ g z)).toNNReal : ℝ) * ‖invD (fderiv ℝ g z) a‖ ^ 2)]
      exact invD_sq kn lt (hz zd) ha
    · rw [show F (g z) = 0 from indicator_of_notMem h _,smul_zero,norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _

end Surface.Weyl
end
