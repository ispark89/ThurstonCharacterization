/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.SobolevStokes
public import Foundations.Quasiconformal.AhlforsBers.PrincipalPotential

@[expose] public section
/-! # The compact-density Cauchy potential is a weak Sobolev solution. -/
open MeasureTheory Filter Set Topology Complex Metric
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Beltrami Surface.Weyl

theorem cauchySmooth_contDiff {ε : ℝ} (he : 0 < ε) {h : ℂ → ℂ} (hi : Integrable h) :
    ContDiff ℝ 1 (cauchySmooth ε h) := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun w => (cauchySmooth_hasFDerivAt he hi w).differentiableAt,?_⟩
  have hc : Continuous (fun w : ℂ => ∫ z : ℂ, cauchySmoothDerivIntegrand ε h w z) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun z => 3*ε⁻¹*‖h z‖)
    · exact Eventually.of_forall fun w => (cauchySmoothDerivIntegrand_integrable he hi w).aestronglyMeasurable
    · exact Eventually.of_forall fun w => Eventually.of_forall fun z => by
        rw [cauchySmoothDerivIntegrand,norm_smul,norm_neg]
        exact (mul_le_mul_of_nonneg_left (cauchyRegDeriv_norm he (z-w)) (norm_nonneg _)).trans_eq (mul_comm _ _)
    · exact hi.norm.const_mul _
    · exact Eventually.of_forall fun z =>
        (show Continuous (fun w : ℂ => cauchySmoothDerivIntegrand ε h w z) from by
          unfold cauchySmoothDerivIntegrand
          exact (show Continuous (fun w : ℂ => -(h z)) from continuous_const).smul
            ((cauchyRegDeriv_continuous he).comp (continuous_const.sub continuous_id))).continuousAt.tendsto
  have eq : fderiv ℝ (cauchySmooth ε h) =
      fun w => (-(1/(Real.pi:ℂ))) • ∫ z : ℂ, cauchySmoothDerivIntegrand ε h w z := by
    funext w
    exact (cauchySmooth_hasFDerivAt he hi w).fderiv
  rw [eq]
  exact (show Continuous (fun w : ℂ => -(1/(Real.pi:ℂ))) from continuous_const).smul hc

theorem cauchySmooth_partial_x {ε : ℝ} (he : 0 < ε) (f : PlaneLp 2) (hi : Integrable (⇑f)) (w : ℂ) :
    fderiv ℝ (cauchySmooth ε f) w 1 =
      (1/(Real.pi:ℂ)) * (massPair ε (beurlingL2 f) w + massPair ε f w) := by
  have i : Integrable (fun z : ℂ => beurlingReg ε (z-w) * f z) :=
    (memLp_translate (beurlingReg_memLp he) w).integrable_mul (Lp.memLp f)
  have j : Integrable (fun z : ℂ => (massReg ε (z-w) : ℂ) * f z) :=
    (memLp_translate (massReg_memLp he) w).integrable_mul (Lp.memLp f)
  rw [cauchySmooth_fderiv_apply he hi]
  have eq : (fun z : ℂ => fderiv ℝ (cauchyReg ε) (z-w) 1 * f z) =
      fun z => -(beurlingReg ε (z-w) * f z) + (massReg ε (z-w) : ℂ) * f z := by
    funext z
    have h := cauchyReg_dz he (z-w)
    have h' := cauchyReg_dbar he (z-w)
    unfold dz at h
    unfold dbar at h'
    linear_combination f z * (h+h')
  have k : Integrable (fun z : ℂ => -(beurlingReg ε (z-w) * f z)) := i.neg
  rw [eq,integral_add k j,integral_neg,regularized_beurling_pair he,neg_neg]
  rfl

theorem cauchySmooth_partial_y {ε : ℝ} (he : 0 < ε) (f : PlaneLp 2) (hi : Integrable (⇑f)) (w : ℂ) :
    fderiv ℝ (cauchySmooth ε f) w I =
      (I/(Real.pi:ℂ)) * (massPair ε (beurlingL2 f) w - massPair ε f w) := by
  have i : Integrable (fun z : ℂ => beurlingReg ε (z-w) * f z) :=
    (memLp_translate (beurlingReg_memLp he) w).integrable_mul (Lp.memLp f)
  have j : Integrable (fun z : ℂ => (massReg ε (z-w) : ℂ) * f z) :=
    (memLp_translate (massReg_memLp he) w).integrable_mul (Lp.memLp f)
  rw [cauchySmooth_fderiv_apply he hi]
  have eq : (fun z : ℂ => fderiv ℝ (cauchyReg ε) (z-w) I * f z) =
      fun z => I * (-(beurlingReg ε (z-w) * f z) - (massReg ε (z-w) : ℂ) * f z) := by
    funext z
    have h := cauchyReg_dz he (z-w)
    have h' := cauchyReg_dbar he (z-w)
    unfold dz at h
    unfold dbar at h'
    linear_combination (norm := ring_nf) I*f z * (h-h')
    rw [I_sq]
    ring
  have k : Integrable (fun z : ℂ => -(beurlingReg ε (z-w) * f z)) := i.neg
  rw [eq,integral_const_mul,integral_sub k j,integral_neg,regularized_beurling_pair he,neg_neg]
  unfold massPair
  ring

theorem massPair_test_integrable {ε : ℝ} (he : 0 < ε) (f : PlaneLp 2)
    {φ : ℂ → ℂ} (hφ : MemLp φ 2 volume) (hc : Continuous φ) :
    Integrable (fun w : ℂ => massPair ε f w * φ w) := by
  let F (aw : ℂ × ℂ) : ℂ := (massReg ε aw.1 : ℂ) * (f aw.2 * φ (aw.2-aw.1))
  have hi : Integrable F (volume.prod volume) := mass_translation_integrable he f hφ hc
  have mp : MeasurePreserving (fun wz : ℂ × ℂ => (wz.2-wz.1,wz.2))
      (volume.prod volume) (volume.prod volume) := by
    have h : MeasurePreserving (fun wz : ℂ × ℂ => (-wz.1,wz.2))
        (volume.prod volume) (volume.prod volume) :=
      (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
    simpa only [Function.comp_def,sub_eq_add_neg,add_comm] using
      (measurePreserving_add_prod volume volume).comp h
  have hj : Integrable (fun wz : ℂ × ℂ => (massReg ε (wz.2-wz.1) : ℂ) * f wz.2 * φ wz.1)
      (volume.prod volume) := by
    refine (mp.integrable_comp_of_integrable hi).congr (Eventually.of_forall fun wz => ?_)
    simp only [Function.comp_apply,F,sub_sub_cancel]
    ring
  exact hj.integral_prod_left.congr (Eventually.of_forall fun w => by
    change (∫ z : ℂ, (massReg ε (z-w) : ℂ) * f z * φ w) = massPair ε f w * φ w
    rw [massPair,integral_mul_const])

theorem uniform_integral_test {F : ℝ → ℂ → ℂ} {u φ : ℂ → ℂ}
    (hunif : TendstoUniformly F u (𝓝[>] 0))
    (cu : Continuous u) (cφ : Continuous φ) (cp : HasCompactSupport φ)
    (cf : ∀ᶠ r in 𝓝[>] (0:ℝ), Continuous (F r)) :
    Tendsto (fun r : ℝ => ∫ z : ℂ, F r z * φ z) (𝓝[>] 0) (𝓝 (∫ z : ℂ, u z * φ z)) := by
  have hb := Metric.tendstoUniformly_iff.mp hunif 1 one_pos
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun z => (‖u z‖+1)*‖φ z‖)
  · filter_upwards [cf] with r h
    exact (h.mul cφ).aestronglyMeasurable
  · filter_upwards [hb] with r h
    exact Eventually.of_forall fun z => by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have he := h z
      rw [dist_comm,dist_eq_norm] at he
      calc
        ‖F r z‖ ≤ ‖F r z-u z‖ + ‖u z‖ := by simpa using norm_add_le (F r z-u z) (u z)
        _ ≤ ‖u z‖+1 := by linarith
  · exact ((cu.norm.add continuous_const).mul cφ.norm).integrable_of_hasCompactSupport
      (cp.norm.mul_left)
  · exact Eventually.of_forall fun z => (hunif.tendsto_at z).mul tendsto_const_nhds

theorem cauchyPotential_partial_x {p q : ℝ} (hpq : p.HolderConjugate q) (q2 : q < 2)
    (f : PlaneLp 2) (hf : MemLp f (ENNReal.ofReal p) volume)
    (R : ℝ) (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → f z = 0) :
    IsWeakPartial univ (cauchyPotential f) 1 (fun z => beurlingL2 f z + f z) := by
  intro φ sm cp _
  simp only [Measure.restrict_univ]
  have hi : Integrable (⇑f) := memLp_one_iff_integrable.mp
    (memLp_of_diskSupport (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.memLp f) R hs)
  have cv := cauchyPotential_continuous hpq q2 hf R hs
  have cl : ∀ᶠ r : ℝ in 𝓝[>] 0, Continuous (cauchySmooth (r^2) f) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact cauchySmooth_continuous (sq_pos_of_pos hr) hi
  have left := uniform_integral_test (cauchyPotential_uniform_limit hpq q2 hf R hs) cv
    ((sm.continuous_fderiv (by norm_num)).clm_apply continuous_const) (cp.fderiv_apply ℝ 1) cl
  have hb := massPair_test_tendsto (beurlingL2 f) sm.continuous cp
  have hh := massPair_test_tendsto f sm.continuous cp
  have hr := ((hb.add hh).const_mul (1/(Real.pi:ℂ))).neg
  have hlim : Tendsto (fun r : ℝ => -(1/(Real.pi:ℂ)) *
      ((∫ z : ℂ, massPair (r^2) (beurlingL2 f) z * φ z) + ∫ z : ℂ, massPair (r^2) f z * φ z))
      (𝓝[>] 0) (𝓝 (-(∫ z : ℂ, (beurlingL2 f z+f z)*φ z))) := by
    have eq : (-((1/(Real.pi:ℂ)) * ((Real.pi:ℂ) * (∫ z : ℂ, beurlingL2 f z * φ z) +
        (Real.pi:ℂ) * (∫ z : ℂ, f z * φ z)))) = -(∫ z : ℂ, (beurlingL2 f z+f z)*φ z) := by
      have m : MemLp φ 2 volume := sm.continuous.memLp_of_hasCompactSupport cp
      simp_rw [add_mul]
      have i : Integrable (fun z : ℂ => beurlingL2 f z * φ z) := (Lp.memLp _).integrable_mul m
      have j : Integrable (fun z : ℂ => f z * φ z) := (Lp.memLp _).integrable_mul m
      rw [integral_add i j]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [← eq]
    simpa only [neg_mul] using hr
  apply tendsto_nhds_unique_of_eventuallyEq left hlim
  filter_upwards [self_mem_nhdsWithin] with r rr
  have he := sq_pos_of_pos rr
  have ibp := (Admissible.smooth isOpen_univ (cauchySmooth_contDiff he hi)).partial_parts
    isOpen_univ φ sm cp (subset_univ _) (norm_one (α := ℂ))
  simp only [Measure.restrict_univ] at ibp
  rw [ibp.2.2]
  simp_rw [cauchySmooth_partial_x he f hi,mul_assoc,add_mul,integral_const_mul]
  have i : Integrable (fun z : ℂ => massPair (r^2) (beurlingL2 f) z * φ z) :=
    massPair_test_integrable he _ (sm.continuous.memLp_of_hasCompactSupport cp) sm.continuous
  have j : Integrable (fun z : ℂ => massPair (r^2) f z * φ z) :=
    massPair_test_integrable he _ (sm.continuous.memLp_of_hasCompactSupport cp) sm.continuous
  rw [integral_add i j]
  ring

theorem cauchyPotential_partial_y {p q : ℝ} (hpq : p.HolderConjugate q) (q2 : q < 2)
    (f : PlaneLp 2) (hf : MemLp f (ENNReal.ofReal p) volume)
    (R : ℝ) (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → f z = 0) :
    IsWeakPartial univ (cauchyPotential f) I (fun z => I * (beurlingL2 f z - f z)) := by
  intro φ sm cp _
  simp only [Measure.restrict_univ]
  have hi : Integrable (⇑f) := memLp_one_iff_integrable.mp
    (memLp_of_diskSupport (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.memLp f) R hs)
  have cv := cauchyPotential_continuous hpq q2 hf R hs
  have cl : ∀ᶠ r : ℝ in 𝓝[>] 0, Continuous (cauchySmooth (r^2) f) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact cauchySmooth_continuous (sq_pos_of_pos hr) hi
  have left := uniform_integral_test (cauchyPotential_uniform_limit hpq q2 hf R hs) cv
    ((sm.continuous_fderiv (by norm_num)).clm_apply (continuous_const : Continuous (fun _ : ℂ => I))) (cp.fderiv_apply ℝ I) cl
  have hb := massPair_test_tendsto (beurlingL2 f) sm.continuous cp
  have hh := massPair_test_tendsto f sm.continuous cp
  have hr := ((hb.sub hh).const_mul (I/(Real.pi:ℂ))).neg
  have hlim : Tendsto (fun r : ℝ => -(I/(Real.pi:ℂ)) *
      ((∫ z : ℂ, massPair (r^2) (beurlingL2 f) z * φ z) - ∫ z : ℂ, massPair (r^2) f z * φ z))
      (𝓝[>] 0) (𝓝 (-(∫ z : ℂ, (I*(beurlingL2 f z-f z))*φ z))) := by
    have eq : (-((I/(Real.pi:ℂ)) * ((Real.pi:ℂ) * (∫ z : ℂ, beurlingL2 f z * φ z) -
        (Real.pi:ℂ) * (∫ z : ℂ, f z * φ z)))) = -(∫ z : ℂ, (I*(beurlingL2 f z-f z))*φ z) := by
      have m : MemLp φ 2 volume := sm.continuous.memLp_of_hasCompactSupport cp
      simp_rw [mul_assoc,sub_mul]
      rw [integral_const_mul]
      have i : Integrable (fun z : ℂ => beurlingL2 f z * φ z) := (Lp.memLp _).integrable_mul m
      have j : Integrable (fun z : ℂ => f z * φ z) := (Lp.memLp _).integrable_mul m
      rw [integral_sub i j]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [← eq]
    simpa only [neg_mul] using hr
  apply tendsto_nhds_unique_of_eventuallyEq left hlim
  filter_upwards [self_mem_nhdsWithin] with r rr
  have he := sq_pos_of_pos rr
  have ibp := (Admissible.smooth isOpen_univ (cauchySmooth_contDiff he hi)).partial_parts
    isOpen_univ φ sm cp (subset_univ _) Complex.norm_I
  simp only [Measure.restrict_univ] at ibp
  rw [ibp.2.2]
  simp_rw [cauchySmooth_partial_y he f hi,mul_assoc,sub_mul,integral_const_mul]
  have i : Integrable (fun z : ℂ => massPair (r^2) (beurlingL2 f) z * φ z) :=
    massPair_test_integrable he _ (sm.continuous.memLp_of_hasCompactSupport cp) sm.continuous
  have j : Integrable (fun z : ℂ => massPair (r^2) f z * φ z) :=
    massPair_test_integrable he _ (sm.continuous.memLp_of_hasCompactSupport cp) sm.continuous
  rw [integral_sub i j]
  ring

end Quasiconformal.AhlforsBers
end
