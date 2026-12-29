/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! # A metric estimate from infinitesimal duality on one space at a time -/
open Set Filter Function Topology
open scoped NNReal
noncomputable section
namespace Teichmuller.Deformation
variable {B C E H : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {X : Type*} {Y : Type*} [MetricSpace X] [MetricSpace Y] {Q W : Type}

/-- First-order agreement between the metric and the norm at a point. -/
def MetricChart (c : X → E) (x : X) : Prop :=
  ∀ a : ℝ, 1 < a → ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
    dist y z ≤ a * dist (c y) (c z) ∧ dist (c y) (c z) ≤ a * dist y z

/-- All covectors test the dual norm. No division by a vanishing mass. -/
def Infinitesimal (p : B → X) (mass : Q → ℝ) (pair : Q → B → ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : FiniteDimensional ℂ E)
    (c : X → E) (L : B →L[ℂ] E),
    MetricChart c (p 0) ∧ HasStrictFDerivAt (c ∘ p) L 0 ∧ Surjective L ∧
    ∀ v : B, ∀ b : ℝ, 0 ≤ b → (‖L v‖ ≤ b ↔ ∀ q, pair q v ≤ b * mass q)

omit [NormedSpace ℂ E] in
theorem MetricChart.continuousAt {c : X → E} {x : X} (h : MetricChart c x) :
    ContinuousAt c x := by
  obtain ⟨U,hu,b⟩ := h 2 (by norm_num)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,d,inc⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨min δ (ε/2), lt_min d (by positivity), fun {y} hy => ?_⟩
  obtain ⟨r,s⟩ := lt_min_iff.mp hy
  exact (b y (inc r) x (mem_of_mem_nhds hu)).2.trans_lt (by linarith)

private theorem shrink_rate {k l : ℝ} (h : k < l) :
    ∃ a : ℝ, 1 < a ∧ a * (k + (a - 1)) * a < l := by
  have c : Continuous (fun a : ℝ => a * (k + (a - 1)) * a) := by fun_prop
  have ev := c.continuousAt.eventually (gt_mem_nhds (show
      (1:ℝ) * (k + (1 - 1)) * 1 < l by simpa using h))
  exact ((show ∀ᶠ a : ℝ in 𝓝[>] 1, 1 < a from self_mem_nhdsWithin).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists

private theorem split_surjection [FiniteDimensional ℂ E] (L : B →L[ℂ] E)
    (h : Surjective L) :
    ∃ R : E →L[ℂ] B, L.comp R = (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) := by
  obtain ⟨r,hr⟩ := L.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  exact ⟨r.toContinuousLinearMap, ContinuousLinearMap.ext fun x => LinearMap.congr_fun hr x⟩

private theorem chart_rate {p : B → X} {s : C → Y} {c : X → E} {d : Y → H}
    {L : B →L[ℂ] E} {M : C →L[ℂ] H} [FiniteDimensional ℂ E]
    (cp : ContinuousAt p 0) (cs : ContinuousAt s 0)
    (hc : MetricChart c (p 0)) (hd : MetricChart d (s 0))
    (dp : HasStrictFDerivAt (c ∘ p) L 0) (ds : HasStrictFDerivAt (d ∘ s) M 0)
    (onto : Surjective L)
    (g : X → Y) (D : B →L[ℂ] C) (lift : g ∘ p =ᶠ[𝓝 0] s ∘ D)
    {k : ℝ} (hk : 0 ≤ k) (bound : ∀ v, ‖M (D v)‖ ≤ k * ‖L v‖)
    (l : ℝ) (hl : k < l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, dist x (p 0) < δ → dist y (p 0) < δ →
      dist (g x) (g y) ≤ l * dist x y := by
  let := FiniteDimensional.completeSpace ℂ E
  obtain ⟨R,hr⟩ := split_surjection L onto
  let A := (c ∘ p) ∘ R
  let I := ContinuousLinearEquiv.refl ℂ E
  have dA : HasStrictFDerivAt A (I : E →L[ℂ] E) 0 := by
    rw [show (I : E →L[ℂ] E) = L.comp R from hr.symm]
    exact HasStrictFDerivAt.comp 0 (by rw [map_zero]; exact dp) R.hasStrictFDerivAt
  let inv := dA.localInverse A I 0
  let f := R ∘ inv
  have fi : Tendsto f (𝓝 (c (p 0))) (𝓝 0) := by
    have t := (R.continuous.tendsto 0).comp dA.localInverse_tendsto
    simpa only [A,comp_apply,map_zero] using t
  have df : HasStrictFDerivAt f R (c (p 0)) := by
    have e := R.hasStrictFDerivAt.comp (A 0) dA.to_localInverse
    rw [show A 0 = c (p 0) by simp [A]] at e
    exact e
  have fv : f (c (p 0)) = 0 := by
    rw [← show A 0 = c (p 0) by simp [A]]
    simp [f,inv]
  let V := (d ∘ s) ∘ (D ∘ f)
  have dv : HasStrictFDerivAt V (M.comp (D.comp R)) (c (p 0)) :=
    HasStrictFDerivAt.comp _ (by rw [fv,map_zero]; exact ds)
      (D.hasStrictFDerivAt.comp _ df)
  have op : ‖M.comp (D.comp R)‖ ≤ k := by
    apply (M.comp (D.comp R)).opNorm_le_bound hk
    intro x
    have e : L (R x) = x := DFunLike.congr_fun hr x
    simpa only [e, ContinuousLinearMap.comp_apply] using bound (R x)
  obtain ⟨a,ha,ha'⟩ := shrink_rate hl
  have pa : 0 < a := zero_lt_one.trans ha
  let b : ℝ≥0 := ⟨k + (a-1),by linarith⟩
  obtain ⟨U,hU,lip⟩ := dv.exists_lipschitzOnWith_of_nnNorm_lt b
    (show ‖M.comp (D.comp R)‖ < k + (a - 1) by linarith)
  obtain ⟨J,hJ,j⟩ := hc a ha
  obtain ⟨K,hK,m⟩ := hd a ha
  have ce : Tendsto c (𝓝 (p 0)) (𝓝 (c (p 0))) := hc.continuousAt
  have tc := fi.comp ce
  have td : Tendsto D (𝓝 0) (𝓝 0) := by simpa using D.continuous.tendsto 0
  have eq : ∀ᶠ w in 𝓝 (c (p 0)), c (p (f w)) = w := by
    have e := dA.eventually_right_inverse
    rw [show A 0 = c (p 0) by simp [A]] at e
    exact e
  have ev : ∀ᶠ x in 𝓝 (p 0), x ∈ J ∧ c x ∈ U ∧ g x ∈ K ∧ V (c x) = d (g x) := by
    filter_upwards [hJ,ce hU,ce.eventually eq,(cp.tendsto.comp tc) hJ,
      (cs.tendsto.comp (td.comp tc)) hK,tc.eventually lift] with x xj xu ex pj sk gx
    have e : p (f (c x)) = x := by
      apply dist_le_zero.mp
      simpa only [comp_apply, ex,dist_self,mul_zero] using (j _ pj x xj).1
    change g (p (f (c x))) = s (D (f (c x))) at gx
    rw [e] at gx
    exact ⟨xj,xu,gx.symm ▸ (show s (D (f (c x))) ∈ K from sk),congrArg d gx.symm⟩
  obtain ⟨δ,hδ,ev'⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ,hδ,fun x y hx hy => ?_⟩
  obtain ⟨xj,xu,xk,vx⟩ := ev' hx
  obtain ⟨yj,yu,yk,vy⟩ := ev' hy
  apply (m _ xk _ yk).1.trans
  rw [← vx,← vy]
  calc
    _ ≤ a * (b * (a * dist x y)) := mul_le_mul_of_nonneg_left
      ((lip.dist_le_mul _ xu _ yu).trans (mul_le_mul_of_nonneg_left
        (j _ xj _ yj).2 b.val_nonneg)) pa.le
    _ = a * (k + (a-1)) * a * dist x y := by simp only [mul_assoc]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right ha'.le dist_nonneg

/-- Dual estimates for a lift induce a local bound for the descended map. -/
theorem Infinitesimal.rate {p : B → X} {s : C → Y} {m : Q → ℝ} {n : W → ℝ}
    {u : Q → B → ℝ} {v : W → C → ℝ}
    (hp : Infinitesimal p m u) (hs : Infinitesimal s n v)
    (cp : ContinuousAt p 0) (cs : ContinuousAt s 0) (g : X → Y)
    (D : B →L[ℂ] C) (lift : g ∘ p =ᶠ[𝓝 0] s ∘ D)
    {k : ℝ} (hk : 0 ≤ k)
    (dual : ∀ q, ∃ r, m r ≤ k * n q ∧ ∀ w, v q (D w) = u r w)
    (l : ℝ) (hl : k < l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, dist x (p 0) < δ → dist y (p 0) < δ →
      dist (g x) (g y) ≤ l * dist x y := by
  obtain ⟨E,_,_,_,c,L,hc,dp,onto,eq⟩ := hp
  obtain ⟨H,_,_,_,d,M,hd,ds,_,eq'⟩ := hs
  refine chart_rate cp cs hc hd dp ds onto g D lift hk (fun w => ?_) l hl
  apply (eq' _ _ (mul_nonneg hk (norm_nonneg _))).mpr
  intro q
  obtain ⟨r,b,e⟩ := dual q
  rw [e]
  apply ((eq w _ (norm_nonneg _)).mp le_rfl r).trans
  rw [mul_comm k, mul_assoc]
  exact mul_le_mul_of_nonneg_left b (norm_nonneg _)

end Teichmuller.Deformation
end
