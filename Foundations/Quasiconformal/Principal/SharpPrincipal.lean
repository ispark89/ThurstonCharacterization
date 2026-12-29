/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SharpLinear
public import Foundations.Quasiconformal.Rings.SharpPlanar
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

open Quasiconformal.Rings

theorem dil_le_iff {x K : ℝ} (lt : x < 1) (kp : 1 ≤ K) :
    (1+x)/(1-x) ≤ K ↔ x ≤ (K-1)/(K+1) := by
  rw [div_le_iff₀ (by linarith : 0 < 1-x), le_div_iff₀ (by linarith : 0 < K+1)]
  constructor <;> intro h <;> linarith

theorem principalPlane_sharp {μ : Coeff} {m : ℂ → ℂ}
    (dm : ContDiff ℝ 2 m) (cm : HasCompactSupport m) (rep : ⇑μ =ᵐ[volume] m)
    (small : ‖μ‖ < 1) (R : ℝ) (supp : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → μ z = 0) :
    let F := principalPlane (localizedDensity beurlingL2 R μ)
    (∀ z, 0 < jac (fderiv ℝ F z)) ∧
    IsLeast {K : ℝ | ∀ᵐ z : ℂ, ‖fderiv ℝ F z‖^2 ≤ K * jac (fderiv ℝ F z)}
      ((1+‖μ‖)/(1-‖μ‖)) ∧
    (∀ z, ‖fderiv ℝ F z‖^2 ≤ ((1+‖μ‖)/(1-‖μ‖)) * jac (fderiv ℝ F z)) ∧
    ∀ K, RingOn K univ F → (1+‖μ‖)/(1-‖μ‖) ≤ K := by
  intro F
  obtain ⟨home,c,h⟩ := principalPlane_regular_C2 dm cm rep small R supp
  let D := fun z => fderiv ℝ F z
  have a (z) (K : ℝ) := distortion_iff (D z) (m z) (h z).1 (h z).2.1
    ((h z).2.2.trans_lt small) K
  have kp : 1 ≤ (1+‖μ‖)/(1-‖μ‖) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-‖μ‖)]
    linarith [norm_nonneg μ]
  have up (z) : ‖D z‖^2 ≤ ((1+‖μ‖)/(1-‖μ‖)) * jac (D z) :=
    (a z _).2.mpr ((dil_le_iff ((h z).2.2.trans_lt small) kp).mpr
      ((h z).2.2.trans ((dil_le_iff small kp).mp le_rfl)))
  refine ⟨fun z => (a z 1).1,⟨by exact ae_of_all volume up,?_⟩,up,?_⟩
  · intro K hk
    change ∀ᵐ z : ℂ, ‖D z‖^2 ≤ K * jac (D z) at hk
    obtain ⟨z,hz⟩ := hk.exists
    have p : 1 ≤ K := le_trans (by
      rw [le_div_iff₀ (sub_pos.mpr ((h z).2.2.trans_lt small))]
      linarith [norm_nonneg (m z)]) ((a z K).2.mp hz)
    apply (dil_le_iff small p).mpr
    apply Lp.norm_le_of_ae_bound_top (div_nonneg (by linarith) (by linarith))
    filter_upwards [hk,rep] with x hx e
    rw [e]
    exact (dil_le_iff ((h x).2.2.trans_lt small) p).mp ((a x K).2.mp hx)
  · intro K q
    have p := q.1
    apply (dil_le_iff small p).mpr
    apply Lp.norm_le_of_ae_bound_top (div_nonneg (by linarith) (by linarith))
    filter_upwards [rep] with z e
    have b := q.sharp_ratio isOpen_univ c.continuous.continuousOn home.injective.injOn
      z trivial (c.differentiable one_ne_zero z) (a z K).1.le
    change ‖dbar (D z)‖ ≤ _ * ‖dz (D z)‖ at b
    have eq : dbar (D z) = m z * dz (D z) := (h z).1
    rw [eq,norm_mul] at b
    rw [e]
    exact le_of_mul_le_mul_right b (norm_pos_iff.mpr (h z).2.1)
end Quasiconformal.AhlforsBers
end
