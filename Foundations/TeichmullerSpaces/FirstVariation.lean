/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.SmoothDeformation

@[expose] public section
open Teichmuller.Deformation
/-! # The normalized Cauchy candidate for infinitesimal Beltrami deformation

The integral expression and its cotangent pairing are proved here. This
does not yet prove differentiability of the normalized MRMT solution map.
-/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Thurston.Sphere OnePoint Manifold ContDiff
noncomputable section
namespace Surface.SphereQuadratic

/-- The affine correction imposes the normalization at 0, 1, ∞.
The sign and π are those of the fundamental solution of ∂̄. -/
def _root_.Teichmuller.normalizedCauchyVelocity (μ : ℂ → ℂ) (x : Y) : ℂ :=
  -(1 / (Real.pi : ℂ)) * (cauchyVelocity μ x -
    mobiusField 0 (cauchyVelocity μ (1 : ℂ) - cauchyVelocity μ (0 : ℂ))
      (cauchyVelocity μ (0 : ℂ)) x)

theorem _root_.Teichmuller.normalizedCauchy_zero (μ : ℂ → ℂ) :
    Teichmuller.normalizedCauchyVelocity μ ((0 : ℂ) : Y) = 0 := by
  simp [Teichmuller.normalizedCauchyVelocity,mobiusField]

theorem _root_.Teichmuller.normalizedCauchy_one (μ : ℂ → ℂ) :
    Teichmuller.normalizedCauchyVelocity μ ((1 : ℂ) : Y) = 0 := by
  simp [Teichmuller.normalizedCauchyVelocity,mobiusField]

theorem _root_.Teichmuller.normalizedCauchy_infty (μ : ℂ → ℂ) :
    Teichmuller.normalizedCauchyVelocity μ ∞ = 0 := by
  simp [Teichmuller.normalizedCauchyVelocity,mobiusField,cauchyVelocity]

/-- The normalized candidate is the usual three-pole Cauchy kernel
(with the singular cases at 0 and 1 already handled separately).
In particular the kernel decays cubically at infinity. -/
theorem _root_.Teichmuller.normalizedCauchy_kernel (μ : ℂ → ℂ)
    (hi : ∀ w : ℂ, Integrable (fun z : ℂ => μ z / (z-w))) (w : ℂ) :
    Teichmuller.normalizedCauchyVelocity μ (w : Y) =
      -(1 / (Real.pi : ℂ)) *
        ∫ z : ℂ, μ z * w * (w-1) / (z * (z-1) * (z-w)) := by
  simp only [Teichmuller.normalizedCauchyVelocity,cauchyVelocity,mobiusField,zero_mul,zero_add]
  apply congrArg (fun x : ℂ => -(1 / (Real.pi : ℂ)) * x)
  have ig : Integrable (fun z : ℂ => (μ z / (z-1) - μ z / (z-0)) ) :=
    (hi 1).sub (hi 0)
  have h₁ := integral_sub (hi 1) (hi 0)
  have h₂ := integral_sub (hi w) (ig.const_mul w)
  have h₃ := integral_sub ((hi w).sub (ig.const_mul w)) (hi 0)
  simp only [Pi.sub_apply] at h₃
  rw [← h₁, mul_comm (∫ z : ℂ, μ z / (z-1) - μ z / (z-0)) w,
    sub_add_eq_sub_sub, ← integral_const_mul, ← h₂, ← h₃]
  apply integral_congr_ae
  have nz (a : ℂ) : ∀ᵐ z : ℂ, z ≠ a := ae_iff.mpr (by simp)
  filter_upwards [nz 0,nz 1,nz w] with z z0 z1 zw
  simp only [sub_zero]
  field_simp
  ring

/-- Infinitesimal Möbius motions are annihilated by principal parts.
Thus changing to the normalized Cauchy candidate preserves the pairing,
with the exact scalar −π. -/
theorem _root_.Teichmuller.test_normalized_cauchy {P : Set Y} (hp : P.Finite) (q : Q P)
    (μ : ℂ → ℂ) (hi : ∀ w : ℂ, Integrable (fun z : ℂ => μ z / (z-w))) (k : ℂ) :
    test q μ k =
      ((-(Real.pi : ℂ) * k) *
        ∑ x ∈ hp.toFinset, principal q x * Teichmuller.normalizedCauchyVelocity μ x).re := by
  have van : ∑ x ∈ hp.toFinset, principal q x *
      mobiusField 0 (cauchyVelocity μ (1 : ℂ) - cauchyVelocity μ (0 : ℂ))
        (cauchyVelocity μ (0 : ℂ)) x = 0 :=
    (principal_mem hp q).2 0 _ _
  rw [test_cauchy hp q μ hi]
  apply congrArg Complex.re
  simp only [Teichmuller.normalizedCauchyVelocity,mul_left_comm (principal q _),mul_sub,
    Finset.sum_sub_distrib, ← Finset.mul_sum,van]
  have pn : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- For a compactly supported smooth Beltrami coefficient, the Cauchy
integrals at every finite marked point are absolutely integrable. -/
theorem _root_.Teichmuller.smooth_cauchy_integrable {E : Set Y} (v : Beltrami.smoothFields E) (w : ℂ) :
    Integrable (fun z : ℂ => v.val z / (z-w)) := by
  obtain ⟨f,df,supp,_,eq⟩ := Beltrami.smoothFields_iff.mp v.property
  have c := df.continuous
  obtain ⟨R,hR⟩ := Metric.isBounded_iff_subset_ball (0:ℂ) |>.mp supp.isCompact.isBounded
  have h : IntegrableOn (fun z : ℂ => v.val z / (z-w)) (Metric.ball 0 R) := by
    change Integrable _ (volume.restrict (Metric.ball 0 R))
    simpa only [div_eq_mul_inv,Pi.mul_def,mul_comm] using (cauchy_local w R).mul_of_top_left
      ((Lp.memLp v.val).mono_measure Measure.restrict_le_self)
  have eq' : (fun z : ℂ => v.val z / (z-w)) =ᵐ[volume]
      (Metric.ball 0 R).indicator (fun z : ℂ => v.val z / (z-w)) := by
    filter_upwards [eq] with z ez
    by_cases hz : z ∈ Metric.ball (0:ℂ) R
    · simp [hz]
    · rw [Set.indicator_of_notMem hz,ez]
      have off : f z = 0 := by
        by_contra n
        exact hz (hR (subset_tsupport _ (show z ∈ Function.support f from n)))
      simp [off]
  exact ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr h).congr eq'.symm

/-- The normalized Cauchy expression yields the exact DH real pairing
on every smooth test direction, for every integrable quadratic differential. -/
theorem _root_.Teichmuller.smooth_test_normalized_cauchy {P E : Set Y} (hp : P.Finite) (q : Q P)
    (v : Beltrami.smoothFields E) (k : ℂ) :
    test q v.val k =
      ((-(Real.pi : ℂ) * k) *
        ∑ x ∈ hp.toFinset, principal q x * Teichmuller.normalizedCauchyVelocity v.val x).re :=
  Teichmuller.test_normalized_cauchy hp q v.val (Teichmuller.smooth_cauchy_integrable v) k

end Surface.SphereQuadratic
end
