/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.MassApproximation
public import Foundations.Quasiconformal.AhlforsBers.BadAtom

@[expose] public section
/-! # Off-support representation of the actual L² multiplier -/
open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

theorem beurlingKernel_even (z : ℂ) : beurlingKernel (-z) = beurlingKernel z := by
  simp [beurlingKernel]

/-- On any measurable support separated from the evaluation point,
ordinary dominated convergence suffices for the smooth kernel limit. -/
theorem regularized_limit_separated {s : Set ℂ} (ms : MeasurableSet s)
    {f : ℂ → ℂ} (mf : Measurable f) (fi : IntegrableOn f s)
    (w : ℂ) {d : ℝ} (hd : 0 < d) (sep : ∀ z ∈ s, d ≤ ‖z-w‖) :
    Tendsto (fun r : ℝ => ∫ z in s, beurlingReg (r^2) (z-w) * f z)
      (𝓝[>] 0) (𝓝 (∫ z in s, beurlingKernel (w-z) * f z)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z => (d^2)⁻¹ * ‖f z‖)
  · exact Eventually.of_forall fun r => by
      have mk : Measurable (beurlingReg (r^2)) := by unfold beurlingReg regDen; fun_prop
      exact ((mk.comp (measurable_id.sub measurable_const)).mul mf).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hp : 0 < r := hr
    filter_upwards [ae_restrict_mem ms] with z hz
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (beurlingReg_norm_le_kernel (sq_pos_of_pos hp) (z-w)).trans ?_
    rw [beurlingKernel_norm]
    exact inv_anti₀ (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le (sep z hz) 2)
  · exact fi.norm.const_mul _
  · filter_upwards [ae_restrict_mem ms] with z hz
    have nz : z-w ≠ 0 := by
      have hp := sep z hz
      exact norm_pos_iff.mp (hd.trans_le hp)
    rw [show w-z = -(z-w) by ring,beurlingKernel_even]
    exact (beurlingReg_tendsto (z-w) nz).mul_const _

/-- The smooth L² identity and an almost-everywhere subsequence of the
mass approximation identify the multiplier with its unscaled kernel
integral, at every separated center outside a single null set. -/
theorem beurlingL2_off_support {s : Set ℂ} (ms : MeasurableSet s)
    (f : PlaneLp 2) (fi : IntegrableOn f s)
    (supp : ∀ᵐ z : ℂ, z ∉ s → f z = 0) :
    ∀ᵐ w : ℂ, (∃ d > 0, ∀ z ∈ s, d ≤ ‖z-w‖) →
      -(Real.pi:ℂ) * beurlingL2 f w = ∫ z in s, beurlingKernel (w-z) * f z := by
  obtain ⟨u,hu,hue⟩ := (massAverage_tendstoInMeasure (beurlingL2 f)).exists_seq_tendsto_ae'
  filter_upwards [hue] with w hw
  rintro ⟨d,hd,sep⟩
  have l := (regularized_limit_separated ms (Lp.stronglyMeasurable f).measurable fi w hd sep).comp hu
  have r : Tendsto (fun n : ℕ => ∫ z in s, beurlingReg ((u n)^2) (z-w) * f z)
      atTop (𝓝 (-(Real.pi:ℂ) * beurlingL2 f w)) := by
    apply (tendsto_const_nhds.mul hw).congr'
    filter_upwards [hu.eventually self_mem_nhdsWithin] with n hn
    have hp : 0 < u n := hn
    rw [neg_mul,massAverage_eq hp]
    rw [← regularized_beurling_pair (sq_pos_of_pos hp) w f]
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [supp] with z hz hzs
    rw [hz hzs,mul_zero]
  exact tendsto_nhds_unique r l

/-- For a disk atom, the classical kernel formula holds a.e. off its
doubled disk. No cancellation hypothesis is needed for identification. -/
theorem beurlingL2_off_ball (c : ℂ) {R : ℝ} (hR : 0 < R) (f : PlaneLp 2)
    (supp : ∀ᵐ z : ℂ, z ∉ ball c R → f z = 0) :
    ∀ᵐ w ∂(volume : Measure ℂ).restrict (ball c (2*R))ᶜ,
      -(Real.pi:ℂ) * beurlingL2 f w = ∫ z in ball c R, beurlingKernel (w-z) * f z := by
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict (ball c R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have fi : IntegrableOn f (ball c R) := ((Lp.memLp f).restrict (ball c R)).integrable (by norm_num)
  filter_upwards [ae_restrict_of_ae (beurlingL2_off_support measurableSet_ball f fi supp),
    ae_restrict_mem measurableSet_ball.compl] with w hw hmem
  apply hw
  refine ⟨R,hR,?_⟩
  intro z hz
  have a : 2*R ≤ dist w c := by simpa [mem_ball] using hmem
  have b : dist z c < R := hz
  rw [← dist_eq_norm]
  linarith [dist_triangle w z c,dist_comm z w]

/-- Translate the v80 cancellation estimate to any center. -/
theorem kernel_badAtom_bound (c : ℂ) {R : ℝ} (hR : 0 < R) (f : ℂ → ℂ)
    (mf : Measurable f) (fi : IntegrableOn f (ball c R))
    (zeroMean : (∫ z in ball c R, f z) = 0) :
    IntegrableOn (fun w => ∫ z in ball c R, beurlingKernel (w-z) * f z)
      (ball c (2*R))ᶜ ∧
    (∫ w in (ball c (2*R))ᶜ, ‖∫ z in ball c R, beurlingKernel (w-z) * f z‖) ≤
      kernelHormanderConstant * ∫ z in ball c R, ‖f z‖ := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight c
  have pe : MeasurePreserving e (volume : Measure ℂ) volume :=
    measurePreserving_add_right _ c
  have pre (r : ℝ) : e ⁻¹' ball c r = ball 0 r := by
    ext z
    change dist (z+c) c < r ↔ dist z 0 < r
    simp [dist_eq_norm]
  have pre' (r : ℝ) : e ⁻¹' (ball c r)ᶜ = (ball 0 r)ᶜ := by
    rw [preimage_compl,pre]
  let b : ℂ → ℂ := f ∘ e
  have bi : IntegrableOn b (ball (0:ℂ) R) := by
    rw [← pre]
    exact (pe.integrableOn_comp_preimage e.measurableEmbedding).mpr fi
  have bz : (∫ z in ball (0:ℂ) R, b z) = 0 := by
    rw [← pre,show (∫ z in e ⁻¹' ball c R, b z) = ∫ z in ball c R, f z from
      pe.setIntegral_preimage_emb e.measurableEmbedding f _,zeroMean]
  have bad := badAtom_bound R hR b (mf.comp e.continuous.measurable) bi bz
  let K (w : ℂ) := ∫ z in ball c R, beurlingKernel (w-z) * f z
  let K₀ (w : ℂ) := ∫ z in ball (0:ℂ) R, beurlingKernel (w-z) * b z
  have k (w : ℂ) : K (e w) = K₀ w := by
    unfold K K₀
    rw [← pe.setIntegral_preimage_emb e.measurableEmbedding (fun z => beurlingKernel (e w-z) * f z) (ball c R),pre]
    apply setIntegral_congr_fun measurableSet_ball
    intro z _
    change beurlingKernel (w+c-(z+c))*f (z+c) = beurlingKernel (w-z)*f (z+c)
    rw [add_sub_add_right_eq_sub]
  have ki : IntegrableOn K (ball c (2*R))ᶜ := by
    apply (pe.integrableOn_comp_preimage e.measurableEmbedding).mp
    rw [pre',show K ∘ e = K₀ from funext k]
    exact bad.1
  refine ⟨ki,?_⟩
  calc
    _ = ∫ w in (ball (0:ℂ) (2*R))ᶜ, ‖K₀ w‖ := by
      change (∫ w in (ball c (2*R))ᶜ, ‖K w‖) = _
      rw [← pe.setIntegral_preimage_emb e.measurableEmbedding (fun w => ‖K w‖) _,pre']
      simp_rw [k]
    _ ≤ kernelHormanderConstant * ∫ z in ball (0:ℂ) R, ‖b z‖ := bad.2
    _ = _ := by
      rw [← pre]
      exact congrArg (fun t => kernelHormanderConstant*t)
        (pe.setIntegral_preimage_emb e.measurableEmbedding (fun z => ‖f z‖) _)

/-- The cancellation bound applies to the actual L² Fourier multiplier
on a zero-mean atom in an arbitrary disk. -/
theorem beurlingL2_badAtom_bound (c : ℂ) {R : ℝ} (hR : 0 < R) (f : PlaneLp 2)
    (supp : ∀ᵐ z : ℂ, z ∉ ball c R → f z = 0)
    (zeroMean : (∫ z in ball c R, f z) = 0) :
    IntegrableOn (beurlingL2 f) (ball c (2*R))ᶜ ∧
    (∫ w in (ball c (2*R))ᶜ, ‖beurlingL2 f w‖) ≤
      (kernelHormanderConstant / Real.pi) * ∫ z in ball c R, ‖f z‖ := by
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict (ball c R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have fi : IntegrableOn f (ball c R) := ((Lp.memLp f).restrict (ball c R)).integrable (by norm_num)
  have bad := kernel_badAtom_bound c hR f (Lp.stronglyMeasurable f).measurable fi zeroMean
  have eq := beurlingL2_off_ball c hR f supp
  have eq' : (fun w : ℂ => (-(Real.pi:ℂ))⁻¹ * ∫ z in ball c R, beurlingKernel (w-z) * f z) =ᵐ[
      volume.restrict (ball c (2*R))ᶜ] beurlingL2 f := by
    filter_upwards [eq] with w hw
    rw [← hw,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (neg_ne_zero.mpr Real.pi_ne_zero)),one_mul]
  refine ⟨(bad.1.const_mul _).congr eq',?_⟩
  rw [← integral_congr_ae (eq'.mono fun w hw => congrArg norm hw)]
  simp_rw [norm_mul,norm_inv,norm_neg,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  rw [integral_const_mul]
  calc
    _ ≤ Real.pi⁻¹ * (kernelHormanderConstant * ∫ z in ball c R, ‖f z‖) :=
      mul_le_mul_of_nonneg_left bad.2 (inv_nonneg.mpr Real.pi_pos.le)
    _ = _ := by ring

end Quasiconformal.AhlforsBers
end
