/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.Forcing
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

variable {θ : ℝ} [Fact (1 ≤ ENNReal.ofReal (interpP θ))]
local notation "pθ" => ENNReal.ofReal (interpP θ)

/-- Evaluate every translate at zero on a common larger disk. Uniqueness
of the resolvent turns translation differentiability into spatial regularity. -/
theorem potential_C1 (hθ : θ ∈ Ioo (0:ℝ) 1) (R : ℝ) (μ σ : ℂ → ℂ)
    (dm : ContDiff ℝ 1 μ) (ds : ContDiff ℝ 1 σ)
    (cm : HasCompactSupport μ) (cs : HasCompactSupport σ)
    (ss : ∀ z ∉ ball (0:ℂ) R, σ z = 0)
    {k : ℝ} (bd : ∀ z, ‖μ z‖ ≤ k) (con : k * ‖beurlingLp hθ‖ < 1)
    (f : PlaneLp 2) (hf : MemLp f pθ volume)
    (sf : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → f z = 0)
    (eq : ∀ᵐ z : ℂ, f z = μ z * beurlingL2 f z + σ z) :
    ContDiff ℝ 1 (cauchyPotential f) := by
  let : Fact (1 ≤ ENNReal.ofReal (interpQ θ)) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (interpQ_one_le hθ)⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal (interpQ θ)) (ENNReal.ofReal (interpP θ)) :=
    (interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩).symm.ennrealOfReal
  obtain ⟨A,dA,eA⟩ := coeff_translates dm cm
  obtain ⟨B,dB,eB⟩ := coeff_translates ds cs
  let T := beurlingLp hθ
  have small (w) : ‖A w‖ * ‖T‖ < 1 := by
    have b : ‖A w‖ ≤ k := by
      apply Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans (bd 0))
      filter_upwards [eA w] with z h
      rw [h]; exact bd _
    exact (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans_lt con
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let S := R + (‖x‖ + 1)
  let E := principalEval (p := pθ) S 0 (interpQ_one_le hθ) (interpQ_lt_two hθ)
  let G (w) := E (resolvent T (A w) (diskForcing pθ S (B w)))
  have cg : ContDiffAt ℝ 1 G x := by
    have r : ContDiffAt ℝ 1 (fun a : Coeff × PlaneLp pθ => density T a.1 a.2)
        (A x,diskForcing pθ S (B x)) :=
      ((density_analytic T (A x) _ (small x)).restrictScalars (𝕜 := ℝ)).contDiffAt
    have v := ((diskForcing pθ S).restrictScalars ℝ).contDiff.comp dB
    have a := r.comp x ((dA.prodMk v).contDiffAt (x := x))
    exact ((E.restrictScalars ℝ).contDiff.contDiffAt.comp x a)
  apply cg.congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖x‖ < ‖x‖ + 1 by linarith))] with w hw
  have plus (z : ℂ) (hz : z ∉ ball (0:ℂ) S) : z+w ∉ ball (0:ℂ) R := by
    simp only [mem_ball_zero_iff] at hz ⊢
    unfold S at hz
    have b := norm_sub_norm_le z (-w)
    rw [norm_neg,sub_neg_eq_add] at b
    linarith
  have m := memLp_add_translate (Lp.memLp f) w
  let g : PlaneLp 2 := m.toLp _
  have ge : ∀ᵐ z : ℂ, g z = f (z+w) := m.coeFn_toLp
  have gm : MemLp g pθ volume := (memLp_add_translate hf w).ae_eq m.coeFn_toLp.symm
  have shift := (measurePreserving_add_right (volume : Measure ℂ) w).quasiMeasurePreserving
  have gs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) S → g z = 0 := by
    filter_upwards [ge,shift.ae sf] with z a b h
    exact a.trans (b (plus z h))
  have fs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) S → f z = 0 := by
    filter_upwards [sf] with z a h
    exact a (fun t => h (ball_subset_ball (by unfold S; linarith [norm_nonneg x]) t))
  have bt := beurling_shift (interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩)
    (interpQ_lt_two hθ) w ge hf gm S fs gs
  have rhs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) S → B w z = 0 := by
    filter_upwards [eB w] with z h hz
    exact h.trans (ss _ (plus z hz))
  have eg : ∀ᵐ z : ℂ, g z = A w z * beurlingL2 g z + B w z := by
    filter_upwards [ge,bt,shift.ae eq,eA w,eB w] with z a b c d e
    rw [a,b,d,e]; exact c
  have t := potential_shift w ge 0
  rw [zero_add] at t
  exact t.symm.trans (forced_eval hθ S (A w) (B w) (small w) rhs g gm gs eg)

end Quasiconformal.AhlforsBers
end
