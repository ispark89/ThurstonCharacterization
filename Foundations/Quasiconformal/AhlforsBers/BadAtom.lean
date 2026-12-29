/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.KernelHormander
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
/-! # The cancellation estimate for the bad part of a CZ decomposition

An integrable zero-mean atom in a disk has an integrable Beurling
kernel transform off the doubled disk, with uniform L¹ bound.
This step concerns the actual kernel integral, not yet the equality
of this integral with the L² Fourier multiplier. -/
open MeasureTheory Set Metric Filter Topology
noncomputable section
namespace Quasiconformal.AhlforsBers

def kernelHormanderConstant : ℝ := 10 * ∫ z, tailWeight 1 z

theorem kernelHormanderConstant_nonneg : 0 ≤ kernelHormanderConstant := by
  apply mul_nonneg (by norm_num)
  apply integral_nonneg
  intro z
  unfold tailWeight
  apply indicator_nonneg
  intro x _
  positivity

private theorem restricted_difference (r : ℝ) (h : ℂ) (hh : h ∈ ball (0:ℂ) r) :
    IntegrableOn (fun z => ‖beurlingKernel (z-h) - beurlingKernel z‖)
        (ball (0:ℂ) (2*r))ᶜ ∧
    (∫ z in (ball (0:ℂ) (2*r))ᶜ, ‖beurlingKernel (z-h) - beurlingKernel z‖) ≤
      kernelHormanderConstant := by
  have le : 2*‖h‖ ≤ 2*r := by
    gcongr
    exact (mem_ball_zero_iff.mp hh).le
  have sub : (ball (0:ℂ) (2*r))ᶜ ⊆ (ball (0:ℂ) (2*‖h‖))ᶜ :=
    compl_subset_compl.mpr (ball_subset_ball le)
  simp only [norm_sub_rev (beurlingKernel (_-_)) (beurlingKernel _)]
  exact ⟨(kernelDifference_integrable h).mono_set sub,
    (integral_mono_measure (Measure.restrict_mono sub le_rfl)
      (Eventually.of_forall fun _ => norm_nonneg _) (kernelDifference_integrable h)).trans
      (kernelDifference_integral_le h)⟩

/-- The integral of the cancelled kernel against a disk atom is uniformly
L¹ bounded outside the doubled disk. -/
theorem cancelledAtom_bound (r : ℝ) (b : ℂ → ℂ) (mb : Measurable b)
    (ib : IntegrableOn b (ball (0:ℂ) r)) :
    IntegrableOn (fun z => ∫ h in ball (0:ℂ) r,
      (beurlingKernel (z-h) - beurlingKernel z) * b h) (ball (0:ℂ) (2*r))ᶜ ∧
    (∫ z in (ball (0:ℂ) (2*r))ᶜ,
      ‖∫ h in ball (0:ℂ) r, (beurlingKernel (z-h) - beurlingKernel z) * b h‖) ≤
      kernelHormanderConstant * (∫ h in ball (0:ℂ) r, ‖b h‖) := by
  let μ := volume.restrict (ball (0:ℂ) (2*r))ᶜ
  let ν := volume.restrict (ball (0:ℂ) r)
  let G (z h : ℂ) := (beurlingKernel (z-h) - beurlingKernel z) * b h
  let F (zh : ℂ × ℂ) := G zh.1 zh.2
  have meas : Measurable F := by
    unfold F G
    exact ((beurlingKernel_measurable.comp (measurable_fst.sub measurable_snd)).sub
      (beurlingKernel_measurable.comp measurable_fst)).mul (mb.comp measurable_snd)
  have each : ∀ᵐ h ∂ν, Integrable (fun z => G z h) μ ∧
      (∫ z, ‖G z h‖ ∂μ) ≤ kernelHormanderConstant * ‖b h‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with h hh
    have a := restricted_difference r h hh
    constructor
    · apply (a.1.norm.mul_const ‖b h‖).mono' (by
        unfold G
        exact ((beurlingKernel_measurable.comp (measurable_id.sub measurable_const)).sub
          beurlingKernel_measurable).mul_const (b h) |>.aestronglyMeasurable)
      exact Eventually.of_forall fun z => by
        simp [G]
    · simp only [G,norm_mul,integral_mul_const]
      exact mul_le_mul_of_nonneg_right a.2 (norm_nonneg _)
  have normInt : Integrable (fun h => ∫ z, ‖G z h‖ ∂μ) ν := by
    apply (ib.norm.const_mul kernelHormanderConstant).mono'
      (meas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
    filter_upwards [each] with h hh
    rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
    exact hh.2
  have big : Integrable F (μ.prod ν) :=
    (integrable_prod_iff' meas.aestronglyMeasurable).mpr ⟨each.mono fun _ e => e.1,normInt⟩
  refine ⟨big.integral_prod_left,?_⟩
  change (∫ z, ‖∫ h, G z h ∂ν‖ ∂μ) ≤ _
  calc
    _ ≤ ∫ z, ∫ h, ‖G z h‖ ∂ν ∂μ :=
      integral_mono_ae big.integral_prod_left.norm big.integral_norm_prod_left
        (Eventually.of_forall fun z => norm_integral_le_integral_norm _)
    _ = ∫ h, ∫ z, ‖G z h‖ ∂μ ∂ν := integral_integral_swap big.norm
    _ ≤ ∫ h, kernelHormanderConstant * ‖b h‖ ∂ν :=
      integral_mono_ae normInt (ib.norm.const_mul _) (each.mono fun _ e => e.2)
    _ = _ := integral_const_mul _ _

/-- When an atom has zero integral, the cancelled and ordinary off-support
kernel integrals agree. -/
theorem atom_integral_eq_cancelled (r : ℝ) (b : ℂ → ℂ) (mb : Measurable b)
    (ib : IntegrableOn b (ball (0:ℂ) r)) (zeroMean : (∫ h in ball (0:ℂ) r, b h) = 0)
    (z : ℂ) (hz : z ∈ (ball (0:ℂ) (2*r))ᶜ) (hr : 0 < r) :
    (∫ h in ball (0:ℂ) r, beurlingKernel (z-h) * b h) =
      ∫ h in ball (0:ℂ) r, (beurlingKernel (z-h) - beurlingKernel z) * b h := by
  have nz : 2*r ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
  have ii : IntegrableOn (fun h => beurlingKernel (z-h) * b h) (ball (0:ℂ) r) := by
    apply (ib.norm.const_mul ((r^2)⁻¹)).mono'
      ((beurlingKernel_measurable.comp (measurable_const.sub measurable_id)).mul mb).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with h hh
    have bnd : r ≤ ‖z-h‖ := by linarith [mem_ball_zero_iff.mp hh,norm_sub_norm_le z h]
    change ‖beurlingKernel (z-h)*b h‖ ≤ _
    rw [norm_mul,beurlingKernel_norm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by gcongr)) (norm_nonneg _)
  simp_rw [sub_mul]
  rw [integral_sub ii (ib.const_mul _),integral_const_mul,zeroMean,mul_zero,sub_zero]

/-- The standard CZ bad-atom estimate: the off-support ordinary kernel
transform of a zero-mean disk atom is L¹ controlled uniformly in radius. -/
theorem badAtom_bound (r : ℝ) (hr : 0 < r) (b : ℂ → ℂ) (mb : Measurable b)
    (ib : IntegrableOn b (ball (0:ℂ) r)) (zeroMean : (∫ h in ball (0:ℂ) r, b h) = 0) :
    IntegrableOn (fun z => ∫ h in ball (0:ℂ) r, beurlingKernel (z-h) * b h)
        (ball (0:ℂ) (2*r))ᶜ ∧
    (∫ z in (ball (0:ℂ) (2*r))ᶜ, ‖∫ h in ball (0:ℂ) r, beurlingKernel (z-h) * b h‖) ≤
      kernelHormanderConstant * (∫ h in ball (0:ℂ) r, ‖b h‖) := by
  have h := cancelledAtom_bound r b mb ib
  have e : (fun z => ∫ h in ball (0:ℂ) r, beurlingKernel (z-h) * b h) =ᵐ[
    volume.restrict (ball (0:ℂ) (2*r))ᶜ]
    (fun z => ∫ h in ball (0:ℂ) r, (beurlingKernel (z-h) - beurlingKernel z) * b h) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball.compl] with z hz
    exact atom_integral_eq_cancelled r b mb ib zeroMean z hz hr
  exact ⟨h.1.congr e.symm,(integral_congr_ae (e.mono fun z ez => congrArg norm ez)).trans_le h.2⟩

end Quasiconformal.AhlforsBers
end
