/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.GlobalInverse
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

theorem smooth_model_regular {μ : ℂ → ℂ} (dm : ContDiff ℝ 2 μ) (cm : HasCompactSupport μ)
    {k : ℝ} (bd : ∀ z, ‖μ z‖ ≤ k) (kl : k < 1) :
    ∃ g : ℂ ≃ₜ ℂ, ContDiff ℝ 1 g ∧ ∀ z, dbar (fderiv ℝ g z) = μ z * dz (fderiv ℝ g z) ∧ dz (fderiv ℝ g z) ≠ 0 := by
  obtain ⟨u,du,tu,eq⟩ := log_derivative dm cm bd kl
  obtain ⟨F,c,d⟩ := integrate_log (dm.of_le (by norm_num)) du eq
  have inj (z) : Injective (fderiv ℝ F z) := by
    rw [d]
    apply differential_inj
    rw [norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr (exp_ne_zero _)) ((bd z).trans_lt kl)
  have tm : Tendsto μ (cobounded ℂ) (𝓝 0) := by
    rw [Metric.cobounded_eq_cocompact]
    apply tendsto_const_nhds.congr'
    filter_upwards [cm.isCompact.compl_mem_cocompact] with z hz
    exact (image_eq_zero_of_notMem_tsupport hz).symm
  have a := (Complex.continuous_exp.tendsto _).comp tu
  have l := (a.smul (tendsto_const_nhds (x:=ContinuousLinearMap.id ℝ ℂ))).add
    ((a.mul tm).smul (tendsto_const_nhds (x:=conjCLE.toContinuousLinearMap)))
  have t : Tendsto (fderiv ℝ F) (cobounded ℂ) (𝓝 (ContinuousLinearMap.id ℝ ℂ)) := by
    rw [funext d]
    have zz : (0 : ℂ) • conjCLE.toContinuousLinearMap = (0 : ℂ →L[ℝ] ℂ) := by
      ext x : 1
      change (0 : ℂ) * conj x = 0
      rw [zero_mul]
    rw [mul_zero,zz,add_zero,exp_zero,one_smul] at l
    exact l
  refine ⟨(global_inverse c inj t).homeomorph F,c,fun z => ?_⟩
  change dbar (fderiv ℝ F z) = μ z * dz (fderiv ℝ F z) ∧ dz (fderiv ℝ F z) ≠ 0
  rw [d,(differential_parts _ _).1,(differential_parts _ _).2,mul_comm]
  exact ⟨rfl,exp_ne_zero _⟩

theorem smooth_model {μ : ℂ → ℂ} (dm : ContDiff ℝ 2 μ) (cm : HasCompactSupport μ)
    {k : ℝ} (bd : ∀ z, ‖μ z‖ ≤ k) (kl : k < 1) :
    ∃ g : ℂ ≃ₜ ℂ, ContDiff ℝ 1 g ∧ ∀ z, dbar (fderiv ℝ g z) = μ z * dz (fderiv ℝ g z) := by
  obtain ⟨g,c,e⟩ := smooth_model_regular dm cm bd kl
  exact ⟨g,c,fun z => (e z).1⟩
end Quasiconformal.AhlforsBers
end
