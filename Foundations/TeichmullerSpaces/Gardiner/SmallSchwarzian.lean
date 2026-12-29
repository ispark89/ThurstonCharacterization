/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.DeckAutomorphy
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Liouville
@[expose] public section
open Set Filter Topology MeasureTheory Metric Surface.Beltrami
open Quasiconformal.AhlforsBers (actualSolution zero_solution_map actualSolution_analytic)
open scoped ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner

theorem small_circle : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ μ : Coeff, ‖μ‖ < δ →
    ∀ z ∈ sphere (0:ℂ) 1, ‖actualSolution μ z - z‖ ≤ 1/2 := by
  obtain ⟨B,hB,bd⟩ := actualSolution_compact_bound (k := 1/2) (by norm_num) (by norm_num)
    (isCompact_sphere (0:ℂ) 1)
  refine ⟨1/(4*(B+1)),by positivity,(div_lt_one (by positivity)).mpr (by linarith),?_⟩
  intro μ hm z hz
  let F (ν : Coeff) := actualSolution ν z
  have e : F 0 = z := by simp [F,actualSolution,zero_solution_map,Thurston.Sphere.affine]
  have hd : DifferentiableOn ℂ F (ball 0 (1/2)) := by
    intro ν hv
    exact (actualSolution_analytic ν ((mem_ball_zero_iff.mp hv).trans (by norm_num)) z).differentiableAt.differentiableWithinAt
  have maps : MapsTo F (ball 0 (1/2)) (closedBall (F 0) (B+1)) := by
    intro ν hv
    rw [mem_closedBall,e,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (bd ν (mem_ball_zero_iff.mp hv).le z hz)
      (mem_sphere_zero_iff_norm.mp hz).le)
  have b := (lt_div_iff₀ (by positivity : 0 < 4*(B+1))).mp hm
  have h : ‖μ‖ < 1/2 := by nlinarith [mul_nonneg (norm_nonneg μ) hB]
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd maps (mem_ball_zero_iff.mpr h)
  rw [e,dist_eq_norm,dist_zero_right] at d
  exact d.trans (by linarith)

theorem schwarz_unit {f : ℂ → ℂ} (a : ∀ z ∈ closedBall (0:ℂ) 1, AnalyticAt ℂ f z)
    (small : ∀ z ∈ sphere (0:ℂ) 1, ‖f z - z‖ ≤ 1/2) : ‖schwarz f 0‖ ≤ 72 := by
  have h : DiffContOnCl ℂ f (ball 0 1) := by
    refine ⟨fun z hz => (a z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,?_⟩
    rw [closure_ball _ one_ne_zero]
    exact fun z hz => (a z hz).continuousAt.continuousWithinAt
  have c : DiffContOnCl ℂ (fun z => f z - z) (ball (0:ℂ) 1) :=
    h.sub differentiable_id.diffContOnCl
  have l := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one c small
  have d := (a 0 (mem_closedBall_self zero_le_one)).differentiableAt
  rw [show deriv (fun z => f z - z) 0 = deriv f 0 - 1 by
    exact (d.hasDerivAt.sub (hasDerivAt_id' (0:ℂ))).deriv,div_one] at l
  have low : 1/2 ≤ ‖deriv f 0‖ := by
    have t := norm_sub_norm_le (1:ℂ) (deriv f 0)
    rw [norm_one,norm_sub_rev] at t
    linarith
  have up (z : ℂ) (hz : z ∈ sphere (0:ℂ) 1) : ‖f z‖ ≤ 3/2 := by
    linarith [norm_sub_norm_le (f z) z,small z hz,mem_sphere_zero_iff_norm.mp hz]
  have j (n : ℕ) := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n zero_lt_one h up
  have k (n : ℕ) : ‖iteratedDeriv n f 0 / deriv f 0‖ ≤ n.factorial * 3 := by
    rw [norm_div,div_le_iff₀ (by linarith : 0 < ‖deriv f 0‖)]
    have u := j n
    rw [one_pow,div_one] at u
    nlinarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) n.factorial)]
  unfold schwarz
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_pow]
  have e := k 2
  have g := k 3
  norm_num [Nat.factorial] at e g ⊢
  have pos := div_nonneg (norm_nonneg (iteratedDeriv 2 f 0)) (norm_nonneg (deriv f 0))
  nlinarith

theorem rescale_solution (μ : Disk) (z : ℂ) {r : ℝ} (rp : 0 < r) :
    ∃ (ν : Coeff) (a b : ℂ), ‖ν‖ ≤ ‖μ.val‖ ∧ a ≠ 0 ∧
      ∀ x : ℂ, actualSolution ν x = a * planeSolution μ ((r:ℂ)*x+z) + b := by
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast rp.ne'
  let l := (Homeomorph.mulLeft₀ (r:ℂ) nr).trans (Homeomorph.addRight z)
  have an (x : ℂ) : AnalyticAt ℂ l x := by
    change AnalyticAt ℂ (fun y => (r:ℂ)*y+z) x
    fun_prop
  have d (x : ℂ) : deriv (l : ℂ → ℂ) x = r := by
    change deriv (fun y => (r:ℂ)*y+z) x = _
    simp
  have bd : ∀ᵐ x : ℂ, ‖μ.val (l x)‖ ≤ ‖μ.val‖ := by
    filter_upwards [ae_preimage_on_regular l (ae_iff.mp (ae_bound μ.val))] with x hx
    exact not_not.mp (hx ⟨_,(an x).hasStrictDerivAt,by rw [d]; exact nr⟩)
  have lp : MemLp (fun x => μ.val (l x)) ⊤ volume :=
    memLp_top_of_bound ((Lp.stronglyMeasurable μ.val).comp_measurable
      l.continuous.measurable).aestronglyMeasurable _ bd
  let v := lp.toLp (fun x => μ.val (l x))
  have le : ‖v‖ ≤ ‖μ.val‖ := by
    apply Lp.norm_le_of_ae_bound_top (norm_nonneg μ.val)
    filter_upwards [lp.coeFn_toLp,bd] with x hx b using hx.symm ▸ b
  let ν : Disk := ⟨v,mem_ball_zero_iff.mpr (le.trans_lt (mem_ball_zero_iff.mp μ.property))⟩
  have eq : ∀ᵐ x : ℂ, x ∈ (univ : Set ℂ) →
      ν.val x = μ.val (l x) * conj (deriv l x) / deriv l x := by
    filter_upwards [lp.coeFn_toLp] with x hx _
    rw [d,Complex.conj_ofReal,mul_div_cancel_right₀ _ nr]
    exact hx
  have hol := affine_change (μ := ν) (ν := μ) isOpen_univ
    (fun x _ => (an x).differentiableAt.differentiableWithinAt) l.injective.injOn eq
  let G := (planeSolution ν).symm.trans (l.trans (planeSolution μ))
  change DifferentiableOn ℂ G (planeSolution ν '' univ) at hol
  rw [image_univ,(planeSolution ν).surjective.range_eq,differentiableOn_univ] at hol
  obtain ⟨a,b,na,e⟩ := entire_linear G hol
  refine ⟨v,a⁻¹,-(a⁻¹*b),le,inv_ne_zero na,fun x => ?_⟩
  have t := e (planeSolution ν x)
  change planeSolution μ (l ((planeSolution ν).symm (planeSolution ν x))) = _ at t
  rw [Homeomorph.symm_apply_apply] at t
  change planeSolution ν x = a⁻¹ * planeSolution μ (l x) + _
  rw [t,mul_add,inv_mul_cancel_left₀ na]
  ring

end Teichmuller.Gardiner
end
