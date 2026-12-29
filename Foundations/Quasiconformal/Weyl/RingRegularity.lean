/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.Stepanov
public import Foundations.Quasiconformal.Rings.RingArea
public import Foundations.Quasiconformal.Weyl.Admissible
public import Foundations.Quasiconformal.Weyl.EnergyBound
public import Mathlib.MeasureTheory.Covering.Besicovitch

@[expose] public section
open Quasiconformal.Rings

open Filter Topology Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Surface.Weyl

/-- A finite planar measure has finite upper quadratic density at
Lebesgue-almost every point, even if it has a singular part. -/
private theorem upper_density (ν : Measure ℂ) [IsFiniteMeasure ν] :
    ∀ᵐ x : ℂ, ∃ M : ℝ, 0 < M ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ν.real (closedBall x r) ≤ M * r ^ 2 := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume,
    Measure.rnDeriv_lt_top ν volume] with x h fin
  have t := (ENNReal.tendsto_toReal fin.ne).comp h
  let B := (ν.rnDeriv volume x).toReal + 1
  have bp : 0 < volume.real (ball (0:ℂ) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have pos : 0 < B := by unfold B; positivity
  refine ⟨B * volume.real (ball (0:ℂ) 1), mul_pos pos bp, ?_⟩
  filter_upwards [self_mem_nhdsWithin, t.eventually
    (gt_mem_nhds (show (ν.rnDeriv volume x).toReal < B by simp [B]))] with r hr bd
  change 0 < r at hr
  change (ν (closedBall x r) / volume (closedBall x r)).toReal < B at bd
  rw [ENNReal.toReal_div] at bd
  change ν.real (closedBall x r) / volume.real (closedBall x r) < B at bd
  have rp : 0 < volume.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne
  refine ((div_lt_iff₀ rp).mp bd).le.trans_eq ?_
  rw [Measure.addHaar_real_closedBall volume x hr.le, Complex.finrank_real_complex]
  ring

/-- Localize the pullback of area to a compact set, then apply the
density estimate and Stepanov's theorem on its interior. -/
private theorem ae_differentiable_patch {D t : Set ℂ} {f : ℂ → ℂ}
    (kt : IsCompact t) (sub : t ⊆ D) (cf : ContinuousOn f D) (inj : InjOn f D)
    {C : ℝ} (hC : 0 < C) (bo : ∀ (x y : ℂ) (r : ℝ), 0 < r →
      closedBall x (4*r) ⊆ D → dist y x ≤ r →
      dist (f y) (f x) ^ 2 ≤ C * volume.real (f '' ball x (4*r))) :
    ∀ᵐ x : ℂ, t ∈ 𝓝 x → DifferentiableAt ℝ f x := by
  obtain ⟨ν, fin, eq⟩ := pullArea kt (cf.mono sub) (inj.mono sub)
  filter_upwards [upper_density ν, stepanov f] with x h hx xt
  obtain ⟨M, hM, b⟩ := h
  obtain ⟨δ, hδ, sm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp b
  change 0 < δ at hδ
  obtain ⟨ε, hε, inc⟩ := nhds_basis_closedBall.mem_iff.mp xt
  apply hx
  refine ⟨Real.sqrt (16*C*M), by positivity, ?_⟩
  filter_upwards [ball_mem_nhds x (show 0 < ε/4 by positivity),
    ball_mem_nhds x (show 0 < δ/4 by positivity)] with y ny dy
  by_cases e : y = x
  · simp [e]
  have hxy := dist_pos.mpr e
  have small : closedBall x (4*dist y x) ⊆ t :=
    (closedBall_subset_closedBall (show 4 * dist y x ≤ ε by linarith [mem_ball.mp ny])).trans inc
  have le := bo x y (dist y x) hxy (small.trans sub) le_rfl
  have b' : ν.real (closedBall x (4 * dist y x)) ≤ M * (4*dist y x)^2 :=
    sm ⟨by positivity, by linarith [mem_ball.mp dy]⟩
  have a : volume.real (f '' ball x (4*dist y x)) = ν.real (ball x (4*dist y x)) := by
    rw [measureReal_def, measureReal_def, eq _ measurableSet_ball (ball_subset_closedBall.trans small)]
  rw [a] at le
  have l := le.trans (mul_le_mul_of_nonneg_left
    ((measureReal_mono ball_subset_closedBall).trans b') hC.le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact l.trans_eq (by ring)

end Surface.Weyl

namespace Surface.FiniteType
open Surface.Weyl

/-- An area-oscillation estimate implies admissibility, without assuming
a ring bound. This version is usable for locally uniform limits. -/
theorem _root_.Surface.Weyl.admissible_of_osc {D : Set ℂ} {f : ℂ → ℂ}
    (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D)
    (osc : ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℂ) (r : ℝ), 0 < r →
      closedBall x (4*r) ⊆ D → dist y x ≤ r →
      dist (f y) (f x)^2 ≤ C * volume.real (f '' ball x (4*r))) : Admissible D f := by
  refine ⟨cf, ?_, localEnergy_of_osc op cf inj osc⟩
  obtain ⟨C, hC, bo⟩ := osc
  choose! r hr inc using fun x (hx : x ∈ D) => nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  obtain ⟨s, sd, ct, cov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := D) (f := fun x => ball x (r x))
    (fun x hx => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (hr x hx)))
  have ev : ∀ᵐ x : ℂ, ∀ i ∈ s, closedBall i (r i) ∈ 𝓝 x → DifferentiableAt ℝ f x :=
    (ae_ball_iff ct).mpr (fun i hi => ae_differentiable_patch
      (isCompact_closedBall _ _) (inc i (sd hi)) cf inj hC bo)
  filter_upwards [ev] with x h hx
  obtain ⟨i, hi, xi⟩ := mem_iUnion₂.mp (cov hx)
  exact h i hi (mem_of_superset (isOpen_ball.mem_nhds xi) ball_subset_closedBall)

/-- The ring condition implies a.e. real differentiability and locally
uniform L² bounds for directional differences on the whole domain. -/
theorem _root_.Quasiconformal.Rings.RingOn.admissible {D : Set ℂ} {K : ℝ} {f : ℂ → ℂ}
    (q : RingOn K D f) (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D) :
    Admissible D f :=
  admissible_of_osc op cf inj (q.oscillation op cf inj)

end Surface.FiniteType
end
