/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.DomainLimit
public import Mathlib.Analysis.Complex.BranchLogRoot
public import TeichmullerSpace.AnalyticLift
@[expose] public section

open Topology TopologicalSpace Filter Set Metric Complex InnerProductSpace
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

lemma tangent_lens {R : ℝ} (r : 0 < R) {y z : ℂ} (h : ‖y‖ = R)
    (m : z ∈ closedBall 0 R) (n : z ≠ y) : z ∈ ball (-y) (2*R) := by
  have a : y ∈ closedBall (0:ℂ) R := by simpa using h.le
  have b : (0:ℝ) < 1/2 := by norm_num
  have t := strictConvex_closedBall ℝ (0:ℂ) R m a n b b (by norm_num)
  rw [interior_closedBall _ r.ne',mem_ball,dist_zero_right,←smul_add,norm_smul,
    Real.norm_eq_abs,abs_of_pos b] at t
  rw [mem_ball,dist_eq_norm,sub_neg_eq_add]
  linarith

lemma lens_log {R d : ℝ} (r : 0 < R) (hd : 0 < d) {y : ℂ} (h : ‖y‖ = R)
    {g : ℂ → ℂ} (c : ContinuousOn g (ball y d))
    (n : ∀ z ∈ ball y d, g z = 0 → z = y) :
    ∃ L, ContinuousOn L (ball y d ∩ ball (-y) (2*R)) ∧
      EqOn (cexp ∘ L) g (ball y d ∩ ball (-y) (2*R)) := by
  have a : y ∈ closure (ball (0:ℂ) R) := by rw [closure_ball _ r.ne']; simpa using h.le
  obtain ⟨z,m,b⟩ := mem_closure_iff.mp a _ isOpen_ball (mem_ball_self hd)
  have nz : z ≠ y := by rintro rfl; simp [h] at b
  let := ((convex_ball y d).inter (convex_ball (-y) (2*R))).contractibleSpace
    ⟨z,m,tangent_lens r h (ball_subset_closedBall b) nz⟩
  apply Complex.exists_continuousOn_eqOn_exp_comp (by unfold IsSimplyConnected; infer_instance)
    (isOpen_ball.inter isOpen_ball) (c.mono inter_subset_left)
  rintro ⟨w,⟨mw,bw⟩,e⟩
  rw [n w mw e,mem_ball,dist_eq_norm,sub_neg_eq_add,←two_smul ℝ,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),h] at bw
  exact lt_irrefl _ bw

def logPeak (L : ℂ) := 1 - L⁻¹

lemma logPeak_gt {L : ℂ} (h : ‖cexp L‖ < 1) : 1 < ‖logPeak L‖ := by
  rw [norm_exp,Real.exp_lt_one_iff] at h
  have n : L ≠ 0 := by rintro rfl; simp at h
  apply lt_of_lt_of_le _ (re_le_norm _)
  rw [logPeak,sub_re,one_re,inv_re]
  linarith [  (div_neg_of_neg_of_pos h (normSq_pos.mpr n))]

lemma peak_cont {Y : Type*} [TopologicalSpace Y] [T1Space Y] {S : Set Y}
    {y : Y} {g L : Y → ℂ} (cg : ContinuousWithinAt g S y) (gy : g y = 0)
    (cl : ContinuousOn L (S \ {y})) (eq : EqOn (cexp ∘ L) g (S \ {y}))
    (sm : ∀ t ∈ S, ‖g t‖ < 1) :
    ContinuousOn (fun t => if t = y then (1:ℂ) else logPeak (L t)) S := by
  intro t m
  by_cases n : t = y
  · subst t
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have b : ‖g y‖ < Real.exp (-ε⁻¹) := by rw [gy,norm_zero]; exact Real.exp_pos _
    filter_upwards [self_mem_nhdsWithin,cg.norm.eventually (gt_mem_nhds b)] with u mu hu
    simp only [ite_true]
    split
    · simpa using he
    next nu =>
      change ‖g u‖ < _ at hu
      rw [← eq (show u ∈ S \ {y} from ⟨mu,nu⟩),Function.comp_apply,norm_exp,Real.exp_lt_exp] at hu
      have a : ε⁻¹ < ‖L u‖ := by linarith [neg_le_abs (L u).re,abs_re_le_norm (L u)]
      rw [dist_eq_norm,logPeak,sub_right_comm,sub_self,zero_sub,norm_neg,norm_inv]
      simpa using one_div_lt_one_div_of_lt (by positivity) a
  have mt : t ∈ S \ {y} := ⟨m,n⟩
  have h := sm t m
  rw [← eq mt,Function.comp_apply] at h
  have nz : L t ≠ 0 := by intro e; simp [e] at h
  have a : ContinuousWithinAt L S t :=
    (continuousWithinAt_inter (isOpen_compl_singleton.mem_nhds n)).mp (cl t mt)
  have a' : ContinuousWithinAt (fun u => logPeak (L u)) S t :=
    continuousWithinAt_const.sub (a.inv₀ nz)
  apply a'.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds n)] with u hu
    exact ite_eq_right hu
  exact ite_eq_right n

lemma peak_analytic {Y : Type*} [TopologicalSpace Y] {S : Set Y} {y : Y}
    {g L : Y → ℂ} (cl : ContinuousOn L (S \ {y})) (eq : EqOn (cexp ∘ L) g (S \ {y}))
    (sm : ∀ t ∈ S, ‖g t‖ < 1) (inj : InjOn g S)
    {f : ℂ → Y} {U : Set ℂ} (op : IsOpen U) (cf : ContinuousOn f U)
    (i : InjOn f U) (m : MapsTo f U (S \ {y})) {z : ℂ} (a : z ∈ U)
    (ha : AnalyticAt ℂ (g ∘ f) z) :
    AnalyticAt ℂ ((fun t => if t = y then (1:ℂ) else logPeak (L t)) ∘ f) z := by
  have e : cexp ∘ L ∘ f =ᶠ[𝓝 z] g ∘ f := by
    filter_upwards [op.mem_nhds a] with w hw using eq (m hw)
  have h : AnalyticAt ℂ (L ∘ f) z := by
    apply Thurston.analyticAt_lift (g := cexp) _ (analyticAt_cexp) (ha.congr e.symm)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds a),self_mem_nhdsWithin] with w hw nw
      simp only [Function.comp_apply]
      rw [show cexp (L (f w)) = g (f w) from eq (m hw),
          show cexp (L (f z)) = g (f z) from eq (m a)]
      exact fun b => nw (i hw a (inj (m hw).1 (m a).1 b))
    filter_upwards [op.mem_nhds a] with w hw using (cl.comp cf m).continuousAt (op.mem_nhds hw)
  have b := sm _ (m a).1
  rw [←eq (m a),Function.comp_apply] at b
  have n : (L ∘ f) z ≠ 0 := by change L (f z) ≠ 0; intro q; simp [q] at b
  apply ((show AnalyticAt ℂ (fun _ => (1:ℂ)) z from analyticAt_const).sub (h.inv n)).congr
  filter_upwards [op.mem_nhds a] with w hw
  simp [logPeak,show f w ≠ y from (m hw).2]
end Uniformization.Perron
