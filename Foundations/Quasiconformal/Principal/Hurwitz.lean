/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.DensityStability
public import Mathlib.Analysis.Complex.AbsMax
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

/-- Noncollision by the maximum principle applied to reciprocal differences. -/
theorem noncollision {U : Set ℂ} (op : IsOpen U) (conn : IsPreconnected U)
    {f : ℂ → ℂ} (af : AnalyticOnNhd ℂ f U) {b : ℂ} (hb : b ∈ U) (nb : f b ≠ 0)
    {F : ℕ → ℂ → ℂ} (a : ∀ n, AnalyticOnNhd ℂ (F n) U)
    (nz : ∀ n z, z ∈ U → F n z ≠ 0)
    (lim : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (z : ℕ → ℂ), (∀ n, z n ∈ U) →
      ∀ t ∈ U, Tendsto z atTop (𝓝 t) → Tendsto (fun n => F (φ n) (z n)) atTop (𝓝 (f t)))
    (x : ℂ) (hx : x ∈ U) : f x ≠ 0 := by
  intro e
  rcases (af x hx).eventually_eq_zero_or_eventually_ne_zero with h|h
  · exact nb (af.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const conn hx h hb)
  obtain ⟨r,pr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (op.mem_nhds hx) (eventually_nhdsWithin_iff.mp h))
  have incl (z) (hz : z ∈ closedBall x r) : z ∈ U := (sub hz).1
  have pick (n) : ∃ w ∈ sphere x r, ‖F n w‖ ≤ ‖F n x‖ := by
    have d : DifferentiableOn ℂ (fun z => (F n z)⁻¹) (closure (ball x r)) :=
      fun z hz => (((a n z (incl z (closure_ball_subset_closedBall hz))).differentiableAt).inv
        (nz n z (incl z (closure_ball_subset_closedBall hz)))).differentiableWithinAt
    obtain ⟨w,hw,m⟩ := Complex.exists_mem_frontier_isMaxOn_norm (isBounded_ball (x:=x) (r:=r))
      ⟨x,mem_ball_self pr⟩ d.diffContOnCl
    have nw := norm_pos_iff.mpr (nz n w (incl w (closure_ball_subset_closedBall (frontier_subset_closure hw))))
    have le : ‖(F n x)⁻¹‖ ≤ ‖(F n w)⁻¹‖ := m (subset_closure (mem_ball_self pr))
    rw [norm_inv,norm_inv] at le
    exact ⟨w,frontier_ball_subset_sphere hw,(inv_le_inv₀ (norm_pos_iff.mpr (nz n x hx)) nw).mp le⟩
  choose w hw le using pick
  obtain ⟨t,ht,φ,mono,l⟩ := (isCompact_sphere x r).tendsto_subseq hw
  have ht' := sphere_subset_closedBall ht
  have lt := lim φ mono (w ∘ φ) (fun n => incl _ (sphere_subset_closedBall (hw _))) t (incl t ht') l
  have lx := lim φ mono (fun _ => x) (fun _ => hx) x hx tendsto_const_nhds
  have ne : t ≠ x := by rintro rfl; simp [pr.ne] at ht
  have q := le_of_tendsto_of_tendsto' lt.norm lx.norm (fun n => le (φ n))
  rw [e,norm_zero] at q
  exact (sub ht').2 ne (norm_le_zero_iff.mp q)

end Quasiconformal.AhlforsBers
end
