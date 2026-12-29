/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.AEConvergence

@[expose] public section
/-! # Uniform spherical stability of normalized MRMT solutions. -/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory Metric Bornology
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Beltrami
open Quasiconformal.AhlforsBers
variable {a : ℕ → Disk} {μ : Disk} {k : ℝ}

private theorem solution_coe (μ : Disk) (z : ℂ) :
    (solution μ).val (z:Y) = (planeSolution μ z:Y) :=
  (south.left_inv (finite_image (normalized μ).2.2 z)).symm

/-- Stability on the compact Riemann sphere (hence uniform convergence
in its compatible compact Hausdorff uniformity), not only locally
uniform convergence in affine coordinates. -/
theorem normalizedSolution_tendsto_ae (kn : 0 ≤ k) (kl : k < 1)
    (ha : ∀ n, ‖(a n).val‖ ≤ k)
    (conv : ∀ᵐ z : ℂ, Tendsto (fun n => (a n).val z) atTop (𝓝 (μ.val z))) :
    Tendsto (fun n => (solution (a n)).val.toContinuousMap) atTop
      (𝓝 (solution μ).val.toContinuousMap) := by
  have lim := planeSolution_tendsto_ae kn kl ha conv
  let r := (1+k)/2
  have rp : 0 < r := by dsimp [r]; linarith
  have rl : r < 1 := by dsimp [r]; linarith
  have le : k ≤ r := by dsimp [r]; linarith
  have hm (n : ℕ) : (planeSolution (a n)).toContinuousMap ∈ motionClosure rl :=
    planeSolution_mem_motionClosure (a n) rp rl ((ha n).trans le)
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro S cs U op sub
  have ct : Tendsto (OnePoint.some : ℂ → Y) (cobounded ℂ) (𝓝 (∞:Y)) := by
    rw [Metric.cobounded_eq_cocompact,← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  have bounded : ∃ N : ℝ, ∀ z : ℂ, (z:Y) ∈ S → N < ‖z‖ →
      ∀ n, (solution (a n)).val (z:Y) ∈ U := by
    by_cases hi : (∞:Y) ∈ S
    · have nU : U ∈ 𝓝 (∞:Y) := op.mem_nhds (by simpa [(normalized μ).2.2] using sub hi)
      obtain ⟨M,_,hM⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0:ℂ)).mem_iff.mp (ct.eventually_mem nU)
      obtain ⟨N,_,hN⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0:ℂ)).mem_iff.mp
        (motionClosure_eventually_large rp.le rl (M+1))
      refine ⟨N,fun z hz hn n => ?_⟩
      rw [solution_coe]
      apply hM
      have e := hN (show z ∉ closedBall (0:ℂ) N from fun hz' => (not_le_of_gt hn) (mem_closedBall_zero_iff.mp hz'))
        _ (hm n)
      exact fun he => by
        have hh := mem_closedBall_zero_iff.mp he
        change M+1 ≤ ‖planeSolution (a n) z‖ at e
        linarith
    · have cS : ContinuousOn south S := south.continuousOn.mono (fun y hy => by
        rw [south_source]; exact fun eq => hi (mem_singleton_iff.mp eq ▸ hy))
      obtain ⟨N,bN⟩ := cs.exists_bound_of_continuousOn cS
      refine ⟨N,fun z hz hn n => ?_⟩
      have e := bN _ hz
      rw [south_coe] at e
      exact False.elim ((not_le_of_gt hn) e)
  obtain ⟨N,hN⟩ := bounded
  let T := (OnePoint.some : ℂ → Y) ⁻¹' S ∩ closedBall (0:ℂ) N
  have cT : IsCompact T := (isCompact_closedBall _ _).of_isClosed_subset
    ((cs.isClosed.preimage OnePoint.continuous_coe).inter isClosed_closedBall) inter_subset_right
  have su : MapsTo (planeSolution μ).toContinuousMap T ((OnePoint.some : ℂ → Y) ⁻¹' U) := by
    intro z hz
    have e := sub hz.1
    change (solution μ).val (z:Y) ∈ U at e
    change (planeSolution μ z:Y) ∈ U
    rwa [solution_coe] at e
  have ev := ContinuousMap.tendsto_nhds_compactOpen.mp lim T cT _ (op.preimage OnePoint.continuous_coe) su
  filter_upwards [ev] with n hn z hz
  induction z using OnePoint.rec with
  | infty =>
    change (solution (a n)).val ∞ ∈ U
    rw [(normalized (a n)).2.2]
    simpa [(normalized μ).2.2] using sub hz
  | coe z =>
    by_cases h : ‖z‖ ≤ N
    · change (solution (a n)).val (z:Y) ∈ U
      rw [solution_coe]
      exact hn (show z ∈ T from ⟨hz, mem_closedBall_zero_iff.mpr h⟩)
    · exact hN z hz (lt_of_not_ge h) n

end Surface.Beltrami
end
