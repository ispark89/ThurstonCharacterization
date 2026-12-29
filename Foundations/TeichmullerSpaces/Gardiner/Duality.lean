/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Tactic

@[expose] public section
/-! # The linear part of the Hamilton--Krushkal argument

A finite-dimensional space of test differentials distinguishes
infinitesimal deformation classes. The support of the coefficient
unit ball in each test direction equals the norm of that differential.
Finite-dimensional Hahn--Banach separation then identifies the
infimum norm in each class. This avoids constructing an L¹ duality
isomorphism for the whole space of measurable sections. -/
open Set Function Metric
noncomputable section
namespace Teichmuller.Gardiner

variable {B Q : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- The actual geometric application must establish both the integral
bound and its sharpness (by the signed quadratic direction). -/
structure Pairing (B Q : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  eval : B →ₗ[ℝ] (Q →L[ℝ] ℝ)
  bound : ∀ b q, |eval b q| ≤ ‖b‖ * ‖q‖
  support : ∀ q, ∃ b, ‖b‖ ≤ 1 ∧ eval b q = ‖q‖

variable (D : Pairing B Q)

omit [FiniteDimensional ℝ Q] in
theorem Pairing.norm_le (b : B) : ‖D.eval b‖ ≤ ‖b‖ := by
  apply (D.eval b).opNorm_le_bound (norm_nonneg _)
  intro q
  simpa [Real.norm_eq_abs] using D.bound b q

/-- Every real functional on the dual of Q is evaluation at a differential. -/
private theorem eval_at (f : (Q →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ q : Q, ∀ l : Q →L[ℝ] ℝ, f l = l q := by
  let G : Module.Dual ℝ (Module.Dual ℝ Q) :=
    f.toLinearMap.comp (LinearMap.toContinuousLinearMap :
      (Q →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Q →L[ℝ] ℝ)).toLinearMap
  obtain ⟨q,hq⟩ := (Module.evalEquiv ℝ Q).surjective G
  refine ⟨q,fun l => ?_⟩
  have a := congrArg (fun g : Module.Dual ℝ (Module.Dual ℝ Q) => g l.toLinearMap) hq
  exact a.symm

/-- The integral pairing is onto the finite-dimensional dual. -/
theorem Pairing.surjective : Surjective D.eval := by
  intro v
  by_contra h
  have hn : v ∉ LinearMap.range D.eval := h
  obtain ⟨f,u,sep,hu⟩ := geometric_hahn_banach_closed_point
    (LinearMap.range D.eval).convex (LinearMap.range D.eval).isClosed_of_finiteDimensional hn
  obtain ⟨q,hq⟩ := eval_at f
  have up : 0 < u := by simpa using sep 0 (Submodule.zero_mem _)
  have nz : ‖q‖ ≠ 0 := by
    intro e
    have z : q = 0 := norm_eq_zero.mp e
    rw [hq,z,map_zero] at hu
    linarith
  obtain ⟨b,_,hb⟩ := D.support q
  have s := sep (D.eval (((u+1)/‖q‖) • b)) (LinearMap.mem_range_self _ _)
  rw [hq,map_smul] at s
  change ((u+1)/‖q‖) * D.eval b q < u at s
  rw [hb,div_mul_cancel₀ _ nz] at s
  linarith

/-- Hahn--Banach separation gives a representative with strictly smaller
coefficient norm whenever the norm of its functional is smaller.
Only a strict inequality is needed in Gardiner's proof. -/
theorem Pairing.exists_smaller (μ : B) {k : ℝ} (gap : ‖D.eval μ‖ < k) :
    ∃ ν : B, D.eval ν = D.eval μ ∧ ‖ν‖ < k := by
  let U := D.eval '' ball (0:B) k
  have op : IsOpen U := D.eval.isOpenMap_of_finiteDimensional D.surjective _ isOpen_ball
  have cv : Convex ℝ U := (convex_ball (0:B) k).linear_image D.eval
  by_contra hh
  have hn : D.eval μ ∉ U := by
    rintro ⟨ν,hν,e⟩
    exact hh ⟨ν,e,mem_ball_zero_iff.mp hν⟩
  obtain ⟨f,sep⟩ := geometric_hahn_banach_open_point cv op hn
  obtain ⟨q,hq⟩ := eval_at f
  obtain ⟨a,al,ar⟩ := exists_between gap
  have ap : 0 < a := (norm_nonneg _).trans_lt al
  obtain ⟨b,hb,eq⟩ := D.support q
  have mb : a • b ∈ ball (0:B) k := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos ap]
    exact (mul_le_of_le_one_right ap.le hb).trans_lt ar
  have s := sep (D.eval (a • b)) ⟨_,mb,rfl⟩
  rw [hq,hq,map_smul] at s
  change a * D.eval b q < D.eval μ q at s
  rw [eq] at s
  have bound := (le_abs_self (D.eval μ q)).trans
    (by simpa only [Real.norm_eq_abs] using (D.eval μ).le_opNorm q)
  have le := mul_le_mul_of_nonneg_right al.le (norm_nonneg q)
  linarith

/-- Minimality in an infinitesimal class gives the Hamilton--Krushkal
norm equality, including the case of the zero cotangent space. -/
theorem Pairing.hamilton (μ : B)
    (min : ∀ ν : B, D.eval ν = D.eval μ → ‖μ‖ ≤ ‖ν‖) :
    ‖D.eval μ‖ = ‖μ‖ := by
  refine le_antisymm (D.norm_le μ) ?_
  by_contra! lt
  obtain ⟨ν,eq,small⟩ := D.exists_smaller μ lt
  exact small.not_ge (min ν eq)

/-- Compactness of the finite-dimensional unit ball converts the norm
equality to a single differential giving equality. -/
theorem norming_differential {l : Q →L[ℝ] ℝ} (pos : 0 < ‖l‖) :
    ∃ q : Q, ‖q‖ = 1 ∧ l q = ‖l‖ := by
  let T := closedBall (0:Q) 1
  have c : IsCompact T := isCompact_closedBall _ _
  have ne : T.Nonempty := ⟨0,mem_closedBall_self zero_le_one⟩
  obtain ⟨q,hq,maxq⟩ := c.exists_isMaxOn ne l.continuous.continuousOn
  have qle : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.mp hq
  have up : l q ≤ ‖l‖ := (le_abs_self _).trans (by
    have h := l.le_opNorm q
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) qle))
  have qp : 0 ≤ l q := by
    simpa using maxq (show (0:Q) ∈ T from mem_closedBall_self zero_le_one)
  have lo : ‖l‖ ≤ l q := by
    apply l.opNorm_le_bound qp
    intro x
    by_cases z : x = 0
    · simp [z]
    have nx : 0 < ‖x‖ := norm_pos_iff.mpr z
    let y := ‖x‖⁻¹ • x
    have my : y ∈ T := by
      rw [show T = closedBall (0:Q) 1 from rfl,mem_closedBall_zero_iff]
      simp [y,norm_smul,nx.ne']
    have mn : -y ∈ T := by
      rw [show T = closedBall (0:Q) 1 from rfl,mem_closedBall_zero_iff,norm_neg]
      exact mem_closedBall_zero_iff.mp my
    have hp := maxq my
    have hm := maxq mn
    change l y ≤ l q at hp
    change l (-y) ≤ l q at hm
    rw [map_neg] at hm
    have h : |l y| ≤ l q := abs_le.mpr ⟨by linarith, hp⟩
    change |l (‖x‖⁻¹ • x)| ≤ l q at h
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr nx.le)] at h
    rw [Real.norm_eq_abs]
    simpa only [mul_comm] using (inv_mul_le_iff₀ nx).mp h
  have e := le_antisymm up lo
  refine ⟨q,le_antisymm qle ?_,e⟩
  have b := l.le_opNorm q
  rw [Real.norm_eq_abs,e,abs_of_pos pos] at b
  exact (le_mul_iff_one_le_right pos).mp b

theorem Pairing.hamilton_differential (μ : B) (pos : 0 < ‖μ‖)
    (min : ∀ ν : B, D.eval ν = D.eval μ → ‖μ‖ ≤ ‖ν‖) :
    ∃ q : Q, ‖q‖ = 1 ∧ D.eval μ q = ‖μ‖ := by
  have e := D.hamilton μ min
  obtain ⟨q,hq,b⟩ := norming_differential (show 0 < ‖D.eval μ‖ by rwa [e])
  exact ⟨q,hq,b.trans e⟩

end Teichmuller.Gardiner
