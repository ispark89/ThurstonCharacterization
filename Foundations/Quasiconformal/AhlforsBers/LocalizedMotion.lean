/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.MotionCompactness

@[expose] public section
/-! # Each fixed-cutoff solution is a normalized holomorphic motion. -/
open MeasureTheory Set Filter Topology Metric Surface Thurston Thurston.Sphere
open scoped OnePoint ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Beltrami

theorem zero_solution_map : (solutionMap 0).val = Homeomorph.refl Y := by
  symm
  let μ : Disk := ⟨0,mem_ball_self one_pos⟩
  apply unique_solution (μ := μ) _ ⟨rfl,rfl,rfl⟩
  refine ⟨⟨1,SphereQuadratic.RingQC.ofFT (Surface.FiniteType.RingQC.refl _) positiveId⟩,?_⟩
  have e : affine (Homeomorph.refl Y) = id := by ext z; simp [affine]
  change Equation (0:Coeff) (Homeomorph.refl Y)
  unfold Equation
  rw [e]
  filter_upwards [Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ)] with z hz
  refine ⟨differentiableAt_id,?_⟩
  change (0 : Coeff) z = 0 at hz
  simp [dbar,Complex.I_mul_I]

theorem smul_mem_unit_of_norm_le_one {η : Coeff} (hη : ‖η‖ ≤ 1) {t : ℂ} (ht : t ∈ ball (0:ℂ) 1) :
    ‖t • η‖ < 1 := by
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hη).trans_lt (mem_ball_zero_iff.mp ht)

def cutoffDisk (R : ℝ) (μ : Disk) : Disk :=
  ⟨diskCoeff R μ.val, mem_ball_zero_iff.mpr ((diskCoeff_norm R μ.val).trans_lt
    (mem_ball_zero_iff.mp μ.property))⟩

theorem cutoff_planeSolution (R : ℝ) (μ : Disk) (z : ℂ) :
    planeSolution (cutoffDisk R μ) z = actualLocalized R μ.val z := rfl

def cutoffMotion (R : ℝ) (η : Coeff) (hη : ‖η‖ ≤ 1) : PlaneMotion where
  eval t z := actualLocalized R (t • η) z
  start z := by simp [actualLocalized,zero_solution_map,affine]
  hol z := fun t ht => by
    apply DifferentiableAt.differentiableWithinAt
    exact (DifferentiableAt.comp (g := fun μ : Coeff => actualLocalized R μ z) (f := fun t : ℂ => t • η) t ((actualLocalized_analytic R z (t • η) (smul_mem_unit_of_norm_le_one hη ht)).differentiableAt)
      (differentiableAt_id.smul_const η))
  inj t ht := (planeSolution (cutoffDisk R ⟨t • η,mem_ball_zero_iff.mpr (smul_mem_unit_of_norm_le_one hη ht)⟩)).injective
  cont t ht := (planeSolution (cutoffDisk R ⟨t • η,mem_ball_zero_iff.mpr (smul_mem_unit_of_norm_le_one hη ht)⟩)).continuous
  fix0 t ht := (actualLocalized_anchors R (t • η) (smul_mem_unit_of_norm_le_one hη ht)).1
  fix1 t ht := (actualLocalized_anchors R (t • η) (smul_mem_unit_of_norm_le_one hη ht)).2

theorem cutoff_mem_motionRange {k : ℝ} (kp : 0 < k) (kl : k < 1) (R : ℝ)
    (μ : Disk) (hm : ‖μ.val‖ ≤ k) :
    (planeSolution (cutoffDisk R μ)).toContinuousMap ∈ range (MotionSlice.continuousMap kl) := by
  let η : Coeff := (k:ℂ)⁻¹ • μ.val
  have normη : ‖η‖ ≤ 1 := by
    dsimp [η]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos kp]
    exact (inv_mul_le_iff₀ kp).mpr (by simpa using hm)
  let s : MotionSlice k := ⟨(cutoffMotion R η normη,(k:ℂ)),by simp [abs_of_pos kp]⟩
  refine ⟨s,?_⟩
  ext z
  change actualLocalized R ((k:ℂ) • η) z = actualLocalized R μ.val z
  rw [show (k:ℂ) • η = μ.val from smul_inv_smul₀ (by exact_mod_cast kp.ne') _]

theorem diskCoeff_tendsto_ae (μ : Coeff) :
    ∀ᵐ z : ℂ, Tendsto (fun n : ℕ => diskCoeff n μ z) atTop (𝓝 (μ z)) := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => diskForcing_ae ⊤ n μ)] with z hz
  apply tendsto_const_nhds.congr'
  obtain ⟨N,hN⟩ := exists_nat_gt ‖z‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : z ∈ ball (0:ℂ) (n:ℝ) :=
    mem_ball_zero_iff.mpr (hN.trans_le (by exact_mod_cast hn))
  change μ z = diskForcing ⊤ n μ z
  rw [hz]
  simp [h]

end Quasiconformal.AhlforsBers
end
