/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SmoothStrip
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

open Quasiconformal.Tensor Quasiconformal.Rings Surface Surface.FiniteType
open scoped Manifold

theorem smooth_analyticQC {g : ℂ ≃ₜ ℂ} {k : ℝ} (cg : ContDiff ℝ 1 g)
    (bd : ∀ z, bound k g z) (kn : 0 ≤ k) (kl : k < 1) :
    AnalyticQC ((1+k)/(1-k)) g := by
  have kp : 1 ≤ (1+k)/(1-k) := by rw [le_div_iff₀ (sub_pos.mpr kl)]; linarith
  refine ⟨kp,fun D op _ p hp => ⟨false,fun y => ?_⟩⟩
  have all (z) (hz : z ∈ D) : ContDiffAt ℝ 1 (g ∘ p) z ∧ bound k (g ∘ p) z := by
    have a : AnalyticAt ℂ p z := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [op.eventually_mem hz] with w hw
      exact mdifferentiableAt_iff_differentiableAt.mp (hp.mdifferentiableAt (op.mem_nhds hw))
    exact Teichmuller.Gardiner.smooth_bound_chain a (b := id) analyticAt_id cg.contDiffAt (bd _) .rfl
  have e : ((1+k)/(1-k)-1)/((1+k)/(1-k)+1) = k := by
    rw [div_eq_iff (by linarith : (1+k)/(1-k)+1 ≠ 0)]
    field_simp [sub_pos.mpr kl]
    ring
  rw [e]
  have ds : D ∩ (g ∘ p) ⁻¹' (chartAt ℂ y).source = D := inter_univ _
  rw [ds]
  change AnalyticPatch k D (g ∘ p)
  exact ⟨(admissible_of_contDiffOn op (fun z hz => (all z hz).1.contDiffWithinAt)).sobolev op,
    ae_of_all volume fun z hz => (all z hz).2⟩

/-- Cylinder existence alone is equivalent to the full sharp ring conclusion
for this principal solution. No modulus bound is assumed in the existence clause. -/
theorem principalPlane_modulus {μ : Coeff} {m : ℂ → ℂ}
    (dm : ContDiff ℝ 2 m) (cm : HasCompactSupport m) (rep : ⇑μ =ᵐ[volume] m)
    (small : ‖μ‖ < 1) (R : ℝ) (supp : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → μ z = 0) :
    let F := principalPlane (localizedDensity beurlingL2 R μ)
    let K := (1+‖μ‖)/(1-‖μ‖)
    ∃ g : ℂ ≃ₜ ℂ, ⇑g = F ∧ AnalyticQC K g ∧
      (∀ A B : Cylinder (∅ : Set ℂ), B.region = g '' A.region →
        A.modulus / K ≤ B.modulus ∧ B.modulus ≤ K * A.modulus) ∧
      ((∀ A : Cylinder (∅ : Set ℂ), ∃ B : Cylinder (∅ : Set ℂ), B.region = g '' A.region) ↔
        IsLeast {J : ℝ | RingQC J g} K) := by
  intro F K
  obtain ⟨h,c,e⟩ := principalPlane_regular_C2 dm cm rep small R supp
  let g := h.homeomorph F
  have bd (z) : bound ‖μ‖ g z := by
    refine ⟨c.differentiable one_ne_zero z,?_⟩
    change ‖dbar (fderiv ℝ F z)‖ ≤ ‖μ‖ * ‖dz (fderiv ℝ F z)‖
    rw [show dbar (fderiv ℝ F z) = m z * dz (fderiv ℝ F z) from (e z).1,norm_mul]
    exact mul_le_mul_of_nonneg_right (e z).2.2 (norm_nonneg _)
  have an := smooth_analyticQC (g := g) c bd (norm_nonneg _) small
  have md := smooth_modulus (g := g) c bd (norm_nonneg _) small
  refine ⟨g,rfl,an,md,?_,?_⟩
  · intro ex
    refine ⟨⟨an.1,fun A => ?_⟩,?_⟩
    · obtain ⟨B,im⟩ := ex A
      exact ⟨B,im,md A B im⟩
    · intro J q
      change RingQC J g at q
      exact (principalPlane_sharp dm cm rep small R supp).2.2.2 J ⟨q.1,fun A _ => q.2 A⟩
  · intro least A
    obtain ⟨B,im,_⟩ := least.1.2 A
    exact ⟨B,im⟩
end Quasiconformal.AhlforsBers
end
