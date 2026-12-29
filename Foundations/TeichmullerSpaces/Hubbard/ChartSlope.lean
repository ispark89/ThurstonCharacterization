/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FlatModel

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat Teichmuller.Extremal
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}

omit [T2Space X] in
/-- Upper metric speed at any regular point, in an arbitrary surface chart.
The factor two lets us work with germs and avoid differentiating the distance. -/
theorem FlatModel.regular_speed (M : FlatModel q K)
    (e : Coordinate X) {x : X} (hs : x ∈ e.val.source) (hx : x ∉ singularSet q) :
    ∀ᶠ y in 𝓝 x, dist (M.e y) (M.e x) ≤
      (2 * ‖stretch 1 (1/K)‖ * Real.sqrt ‖q.coeff e (e.val x)‖) * dist (e.val y) (e.val x) := by
  obtain ⟨_,D,_,f,_,op,_,h0,_,rfl,_,_,_,_,_,nf,_⟩ := regular_local_development hx
  have an := analyticAt_chart_comp op nf.hol h0 e hs
  let d := deriv (e.val ∘ f) 0
  have unit : q.coeff e (e.val (f 0)) * d^2 = 1 := nf.unit _ h0 e hs
  have dn : d ≠ 0 := by intro u; simp [u] at unit
  have prod : Real.sqrt ‖q.coeff e (e.val (f 0))‖ * ‖d‖ = 1 := by
    have un := congrArg (fun z : ℂ => Real.sqrt ‖z‖) unit
    simpa only [norm_mul,norm_pow,Real.sqrt_mul (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _),norm_one,Real.sqrt_one] using un
  have sl := (hasDerivAt_iff_tendsto_slope.mp an.differentiableAt.hasDerivAt).norm
  have lo : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖d‖/2 < ‖slope (e.val ∘ f) 0 w‖ :=
    sl.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr dn)))
  obtain ⟨r,rp,sub⟩ := Metric.isOpen_iff.mp op _ h0
  rw [← nf.map_nhds op h0,eventually_map]
  filter_upwards [eventually_nhdsWithin_iff.mp lo, Metric.ball_mem_nhds (0:ℂ) rp] with w hw wb
  by_cases wz : w = 0
  · simp [wz]
  specialize hw wz
  rw [slope_def_field,sub_zero,norm_div,lt_div_iff₀ (norm_pos_iff.mpr wz),
    Function.comp_apply,Function.comp_apply,← dist_eq_norm] at hw
  have le := M.chord op nf 0 w (((convex_ball _ _).segment_subset
    (Metric.mem_ball_self rp) wb).trans sub)
  rw [sub_zero,dist_comm] at le
  refine (le.trans ((stretch 1 (1/K)).le_opNorm w)).trans ?_
  calc
    _ = (2 * ‖stretch 1 (1/K)‖ * Real.sqrt ‖q.coeff e (e.val (f 0))‖) * (‖d‖/2 * ‖w‖) := by
      linear_combination -‖stretch 1 (1/K)‖ * ‖w‖ * prod
    _ ≤ _ := mul_le_mul_of_nonneg_left hw.le (by positivity)

omit [IsManifold 𝓘(ℂ) ω X] [T2Space X] in
/-- A simple pole gives the integrable inverse square-root growth of speed. -/
theorem chart_sqrt_bound (q : QuadraticDifferential P) (e : Coordinate X)
    {a : ℂ} (ha : a ∈ e.val.target) {m : Bool} (hm : m = true ↔ e.val.symm a ∈ P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝 a, z ≠ a → Real.sqrt ‖q.coeff e z‖ ≤
      if m then B / Real.sqrt ‖z-a‖ else B := by
  cases m with
  | false =>
    have an := q.analytic e a ha (fun h => Bool.false_ne_true (hm.mpr h))
    refine ⟨Real.sqrt ‖q.coeff e a‖ + 1,by positivity,?_⟩
    filter_upwards [an.continuousAt.norm.sqrt.eventually
      (gt_mem_nhds (lt_add_one (Real.sqrt ‖q.coeff e a‖)))] with z hz _
    exact le_of_lt hz
  | true =>
    obtain ⟨u,au,eq⟩ := q.simple e a ha (hm.mp rfl)
    refine ⟨Real.sqrt ‖u a‖ + 1,by positivity,?_⟩
    filter_upwards [au.continuousAt.norm.sqrt.eventually
      (gt_mem_nhds (lt_add_one (Real.sqrt ‖u a‖))),eventually_nhdsWithin_iff.mp eq] with z hz he ne
    simp only [↓reduceIte,le_div_iff₀ (Real.sqrt_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))]
    rw [mul_comm,← Real.sqrt_mul (norm_nonneg _),← norm_mul,he ne]
    exact le_of_lt hz

end Teichmuller.Hubbard
