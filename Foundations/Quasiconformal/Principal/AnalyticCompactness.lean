/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.ImageEnergy
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

open Quasiconformal.Rings Surface.FiniteType

theorem analytic_oscillation {K : ℝ} (kp : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℂ ≃ₜ ℂ), ContDiff ℝ 1 g →
      (∀ z, ‖fderiv ℝ g z‖^2 ≤ K * jac (fderiv ℝ g z)) →
      ∀ x y : ℂ, ∀ r : ℝ, 0 < r → dist y x ≤ r →
      dist (g y) (g x)^2 ≤ C * volume.real (g '' ball x (4*r)) := by
  let m := Real.log 2 / (2*Real.pi)
  have mp : 0 < m := div_pos (Real.log_pos (by norm_num)) (by positivity)
  refine ⟨16*K/m,by positivity,?_⟩
  intro g cg est x y r rp hy
  obtain ⟨A,reg,ma⟩ := round_ring x rp
  obtain ⟨B,hc,bh,im⟩ := ImageEnergy.normalize A
  have q : RingOn 1 univ id := by
    refine ⟨le_rfl,fun A _ => ⟨A,by simp,by simp,by simp⟩⟩
  have span := q.loop_span_post g isOpen_univ continuousOn_id injective_id.injOn
    (x := x) (l := 2*r) (R := 4*r) (by linarith) (subset_univ _) (hy.trans (by linarith))
    B (by rw [im,reg,image_id])
  have area := ImageEnergy.area_bound B hc g cg kp est dist_nonneg span
  have sub : B.region ⊆ ball x (4*r) := by
    rw [im,reg]; exact fun _ h => h.2
  have fin : volume (g '' ball x (4*r)) ≠ ⊤ :=
    (measure_lt_top_mono (image_mono ball_subset_closedBall)
      ((isCompact_closedBall x (4*r)).image g.continuous).measure_lt_top).ne
  have le := area.trans (mul_le_mul_right (measure_mono (image_mono (f := g) sub)) _)
  rw [bh,ma] at le
  have h := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin)).mp le
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal kp.le] at h
  change (dist (g y) (g x)/4)^2 * m ≤ K * volume.real (g '' ball x (4*r)) at h
  rw [div_mul_eq_mul_div,le_div_iff₀ mp]
  linarith

theorem analytic_compactness {K : ℝ} (kp : 0 < K) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (home : IsHomeomorph f)
    (lim : ∀ S, IsCompact S → TendstoUniformlyOn F f atTop S)
    (sm : ∀ n, IsHomeomorph (F n) ∧ ContDiff ℝ 1 (F n) ∧
      ∀ z, ‖fderiv ℝ (F n) z‖^2 ≤ K * jac (fderiv ℝ (F n) z)) :
    Admissible univ f := by
  obtain ⟨C,cp,h⟩ := analytic_oscillation kp
  have c := home.continuous.continuousOn (s := univ)
  refine admissible_of_osc isOpen_univ c home.injective.injOn ⟨C,cp,
    oscillation_of_locallyUniformLimit c (fun {_} o _ => home.isOpenMap _ o)
      (fun S hS _ => lim S hS) cp ?_⟩
  intro x y r rp _ hy
  exact Eventually.of_forall fun n => h ((sm n).1.homeomorph _) (sm n).2.1 (sm n).2.2 x y r rp hy

end Quasiconformal.AhlforsBers
end
