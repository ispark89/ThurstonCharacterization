/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.LocalizedBeurling
public import Mathlib.Analysis.Convolution

@[expose] public section
/-! # Weak convergence of the regularizing mass kernels on L². -/
open MeasureTheory Filter Set Topology Metric Complex
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

theorem memLp_add_translate {g : ℂ → ℂ} {p : ℝ≥0∞} (hg : MemLp g p volume) (w : ℂ) :
    MemLp (fun z => g (z+w)) p volume :=
  hg.comp_measurePreserving (measurePreserving_add_right volume w)

theorem eLpNorm_add_translate {g : ℂ → ℂ} {p : ℝ≥0∞} (hg : AEStronglyMeasurable g volume) (w : ℂ) :
    eLpNorm (fun z => g (z+w)) p volume = eLpNorm g p volume :=
  eLpNorm_comp_measurePreserving hg (measurePreserving_add_right volume w)

theorem two_holder : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]

/-- Integrate a translated L² function against a fixed L² test. -/
def translationPair (f : PlaneLp 2) (φ : ℂ → ℂ) (a : ℂ) : ℂ :=
  ∫ w : ℂ, f w * φ (w-a)

theorem translationPair_bound (f : PlaneLp 2) {φ : ℂ → ℂ} (hφ : MemLp φ 2 volume) (a : ℂ) :
    ‖translationPair f φ a‖ ≤ ‖f‖ * (eLpNorm φ 2 volume).toReal := by
  have htr : MemLp (fun w => φ (w-a)) 2 volume := memLp_translate hφ a
  have h := integral_mul_norm_le_Lp_mul_Lq two_holder (f := ⇑f) (g := fun w => φ (w-a))
    (by simpa using Lp.memLp f) (by simpa using htr)
  unfold translationPair
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  rw [Lp.norm_def]
  have he : eLpNorm (fun w => φ (w-a)) 2 volume = eLpNorm φ 2 volume := by
    simpa [sub_eq_add_neg] using eLpNorm_add_translate hφ.aestronglyMeasurable (-a)
  rw [← he]
  rw [(Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    htr.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num at h ⊢
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  exact h

theorem translationPair_continuous (f : PlaneLp 2) {φ : ℂ → ℂ}
    (hc : Continuous φ) (cp : HasCompactSupport φ) :
    Continuous (translationPair f φ) := by
  obtain ⟨M,hM⟩ := cp.isCompact.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨R,hR⟩ := cp.isCompact.isBounded.subset_closedBall (0:ℂ)
  have hb (x : ℂ) : ‖φ x‖ ≤ |M| := by
    by_cases hx : x ∈ tsupport φ
    · exact (hM x hx).trans (le_abs_self M)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]; positivity
  apply continuous_iff_continuousAt.mpr
  intro a
  let S := closedBall (0:ℂ) (R + ‖a‖ + 1)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hi : Integrable (S.indicator (fun w : ℂ => |M| * ‖f w‖)) := by
    apply (integrable_indicator_iff hS.measurableSet).mpr
    exact ((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact hS |>.norm.const_mul _
  apply tendsto_integral_filter_of_dominated_convergence (bound := S.indicator (fun w => |M| * ‖f w‖))
  · exact Eventually.of_forall fun b => (Lp.aestronglyMeasurable f).mul
      (hc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds a one_pos] with b hb'
    exact Eventually.of_forall fun w => by
      by_cases hw : w ∈ S
      · rw [indicator_of_mem hw,norm_mul]
        exact (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)).trans_eq (mul_comm _ _)
      · have ho : w-b ∉ tsupport φ := by
          intro hz
          have h1 := hR hz
          rw [mem_closedBall,dist_zero_right] at h1
          have h2 : ‖b-a‖ < 1 := by simpa [dist_eq_norm] using hb'
          apply hw
          rw [mem_closedBall,dist_zero_right]
          calc
            ‖w‖ ≤ ‖w-b‖ + ‖b‖ := by simpa using norm_add_le (w-b) b
            _ ≤ R + (‖b-a‖+‖a‖) := add_le_add h1 (by simpa using norm_add_le (b-a) a)
            _ ≤ R + ‖a‖ + 1 := by linarith
        rw [indicator_of_notMem hw,image_eq_zero_of_notMem_tsupport ho,mul_zero,norm_zero]
  · exact hi
  · exact Eventually.of_forall fun w =>
      tendsto_const_nhds.mul (hc.continuousAt.tendsto.comp (continuous_const.sub continuous_id).continuousAt.tendsto)

/-- The positive mass convolutions admit a uniform integrated estimate
against a translated L² test, allowing Fubini without assuming L¹ of f. -/
theorem mass_translation_integrable {ε : ℝ} (he : 0 < ε) (f : PlaneLp 2)
    {φ : ℂ → ℂ} (hφ : MemLp φ 2 volume) (hc : Continuous φ) :
    Integrable (fun aw : ℂ × ℂ => (massReg ε aw.1 : ℂ) * (f aw.2 * φ (aw.2-aw.1)))
      (volume.prod volume) := by
  have mm : Measurable (fun a : ℂ => (massReg ε a : ℂ)) := by
    unfold massReg regDen
    fun_prop
  have am : AEStronglyMeasurable (fun aw : ℂ × ℂ => (massReg ε aw.1 : ℂ) * (f aw.2 * φ (aw.2-aw.1))) (volume.prod volume) :=
    mm.aestronglyMeasurable.comp_fst.mul
      ((Lp.aestronglyMeasurable f).comp_snd.mul
        (hc.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable)
  apply (integrable_prod_iff am).mpr
  constructor
  · exact Eventually.of_forall fun a => by
      change Integrable (fun w : ℂ => (massReg ε a : ℂ) * (f w * φ (w-a)))
      exact ((Lp.memLp f).integrable_mul (memLp_translate hφ a)).const_mul _
  · have hh (a : ℂ) : (∫ w : ℂ, ‖(massReg ε a : ℂ) * (f w * φ (w-a))‖) ≤
        massReg ε a * (‖f‖ * (eLpNorm φ 2 volume).toReal) := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (massReg_nonneg he a)]
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (massReg_nonneg he a)
      have h := integral_mul_norm_le_Lp_mul_Lq two_holder (f := ⇑f) (g := fun w => φ (w-a))
        (by simpa using Lp.memLp f) (by simpa using memLp_translate hφ a)
      rw [Lp.norm_def]
      have ee : eLpNorm (fun w => φ (w-a)) 2 volume = eLpNorm φ 2 volume := by
        simpa [sub_eq_add_neg] using eLpNorm_add_translate hφ.aestronglyMeasurable (-a)
      rw [← ee]
      rw [(Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
        (memLp_translate hφ a).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      norm_num at h ⊢
      rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
      exact h
    apply ((massReg_integrable he).mul_const (‖f‖ * (eLpNorm φ 2 volume).toReal)).mono'
    · exact am.norm.integral_prod_right'
    · exact Eventually.of_forall fun a => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hh a

def massPair (ε : ℝ) (f : PlaneLp 2) (w : ℂ) : ℂ :=
  ∫ z : ℂ, (massReg ε (z-w) : ℂ) * f z

theorem massPair_test_swap {ε : ℝ} (he : 0 < ε) (f : PlaneLp 2)
    {φ : ℂ → ℂ} (hφ : MemLp φ 2 volume) (hc : Continuous φ) :
    (∫ w : ℂ, massPair ε f w * φ w) =
      ∫ a : ℂ, (massReg ε a : ℂ) * translationPair f φ a := by
  let F (aw : ℂ × ℂ) : ℂ := (massReg ε aw.1 : ℂ) * (f aw.2 * φ (aw.2-aw.1))
  have hi : Integrable F (volume.prod volume) := mass_translation_integrable he f hφ hc
  have mp : MeasurePreserving (fun wz : ℂ × ℂ => (wz.2-wz.1,wz.2))
      (volume.prod volume) (volume.prod volume) := by
    have h : MeasurePreserving (fun wz : ℂ × ℂ => (-wz.1,wz.2))
        (volume.prod volume) (volume.prod volume) := by
      exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
    simpa only [Function.comp_def,sub_eq_add_neg,add_comm] using
      (measurePreserving_add_prod volume volume).comp h
  have hj : Integrable (fun wz : ℂ × ℂ => (massReg ε (wz.2-wz.1) : ℂ) * f wz.2 * φ wz.1)
      (volume.prod volume) := by
    refine (mp.integrable_comp_of_integrable hi).congr (Eventually.of_forall fun wz => ?_)
    simp only [Function.comp_apply,F,sub_sub_cancel]
    ring
  calc
    _ = ∫ w : ℂ, ∫ z : ℂ, (massReg ε (z-w) : ℂ) * f z * φ w := by
      congr 1
      funext w
      rw [massPair,integral_mul_const]
    _ = ∫ z : ℂ, ∫ w : ℂ, (massReg ε (z-w) : ℂ) * f z * φ w :=
      integral_integral_swap hj
    _ = ∫ z : ℂ, ∫ a : ℂ, F (a,z) := by
      congr 1
      funext z
      have heq := integral_sub_left_eq_self (f := fun a : ℂ => F (a,z)) volume z
      simpa only [F,sub_sub_cancel,mul_assoc] using heq
    _ = ∫ a : ℂ, ∫ w : ℂ, F (a,w) := (integral_integral_swap hi).symm
    _ = _ := by
      congr 1
      funext a
      rw [translationPair,← integral_const_mul]

theorem massPair_test_tendsto (f : PlaneLp 2) {φ : ℂ → ℂ} (hc : Continuous φ)
    (cp : HasCompactSupport φ) :
    Tendsto (fun r : ℝ => ∫ w : ℂ, massPair (r^2) f w * φ w)
      (𝓝[>] 0) (𝓝 ((Real.pi:ℂ) * ∫ w : ℂ, f w * φ w)) := by
  have hφ : MemLp φ 2 volume := hc.memLp_of_hasCompactSupport cp
  have h := massReg_tendsto (translationPair_continuous f hc cp).measurable
    (translationPair_bound f hφ) (0:ℂ) (translationPair_continuous f hc cp).continuousAt
  simp only [sub_zero,translationPair] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (massPair_test_swap (sq_pos_of_pos hr) f hφ hc).symm

end Quasiconformal.AhlforsBers
end
