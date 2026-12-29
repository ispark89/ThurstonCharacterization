/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.SharpPlanar
public import Foundations.Quasiconformal.Weyl.SurfaceSign

@[expose] public section
open Surface Thurston Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Rings.Branch

private theorem punctured (x : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball x r \ {x}) := by
  have eq : Metric.ball x r \ {x} = (fun z : ℂ => x + Complex.exp z) ''
      {z : ℂ | z.re < Real.log r} := by
    ext y
    constructor
    · rintro ⟨m,n⟩
      have ne : y - x ≠ 0 := sub_ne_zero.mpr n
      refine ⟨Complex.log (y-x),?_,by dsimp; rw [Complex.exp_log ne]; abel⟩
      change (Complex.log (y-x)).re < _
      rw [Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.mpr ne) (by simpa [Metric.mem_ball,dist_eq_norm] using m)
    · rintro ⟨z,h,rfl⟩
      constructor
      · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_exp]
        exact (Real.exp_lt_exp.mpr h).trans_eq (Real.exp_log hr)
      · simp [Complex.exp_ne_zero]
  rw [eq]
  exact (convex_halfSpace_lt Complex.reLm.isLinear _).isPreconnected.image _
    (continuous_const.add Complex.continuous_exp).continuousOn

theorem common_sign {D : Set ℂ} (_o : IsOpen D) (c : IsPreconnected D) (P : ℂ → Prop)
    (h : ∀ x ∈ D, ∀ᶠ y in 𝓝[≠] x, ∀ᶠ z in 𝓝 y, P y ↔ P z) :
    ∃ b : Bool, ∀ x ∈ D, ∀ᶠ y in 𝓝[≠] x, P y ↔ b = false := by
  classical
  let Q := fun x => ∀ᶠ y in 𝓝[≠] x, P y
  have loc (x : ℂ) (hx : x ∈ D) : ∀ᶠ y in 𝓝[≠] x, P y ↔ Q x := by
    obtain ⟨r,p,s⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h x hx))
    have m : ∀ᶠ y in 𝓝[≠] x, y ∈ Metric.ball x r \ {x} :=
      (eventually_nhdsWithin_of_eventually_nhds (Metric.isOpen_ball.eventually_mem
        (Metric.mem_ball_self p))).and self_mem_nhdsWithin
    filter_upwards [m] with y hy
    have eq : ∀ᶠ z in 𝓝[≠] x, P y ↔ P z := by
      filter_upwards [m] with z hz
      exact (punctured x p).induction₂ (fun u v => P u ↔ P v)
        (fun _ t => (s t.1 t.2).filter_mono nhdsWithin_le_nhds)
        (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hy hz
    exact ⟨fun py => eq.mono fun _ t => t.mp py, fun q =>
      let ⟨_,a,b⟩ := (eq.and q).exists; a.mpr b⟩
  have l (x : ℂ) (hx : x ∈ D) : ∀ᶠ y in 𝓝 x, Q x ↔ Q y := by
    obtain ⟨V,i,v,t⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (loc x hx))
    filter_upwards [v.eventually_mem t] with y hy
    by_cases e : y = x
    · simp [e]
    have ev : ∀ᶠ z in 𝓝[≠] y, P z ↔ Q x := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (v.mem_nhds hy),
        mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds e)] with z hz ne
      exact i hz ne
    exact ⟨fun q => ev.mono fun _ a => a.mpr q,fun q =>
      let ⟨_,a,b⟩ := (ev.and q).exists; a.mp b⟩
  by_cases a : ∃ x ∈ D, Q x
  · obtain ⟨x,hx,q⟩ := a
    refine ⟨false,fun y hy => ?_⟩
    have eq := c.induction₂ (fun u v => Q u ↔ Q v)
      (fun _ m => (l _ m).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy
    exact (loc y hy).mono fun z hz => by simpa [eq.mp q] using hz
  · refine ⟨true,fun y hy => ?_⟩
    have n : ¬Q y := fun q => a ⟨y,hy,q⟩
    simpa [n] using loc y hy

variable {X Z : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  {D : Set ℂ} {p : ℂ → X}

omit [T2Space X] in
theorem sheets (o : IsOpen D) (dp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D)
    (x : ℂ) (hx : x ∈ D) :
    ∀ᶠ y in 𝓝[≠] x, ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ D ∧
      (InjOn p V ∨ ∀ z ∈ V, p z = p y) := by
  let a := chartAt ℂ (p x)
  let f := a ∘ p
  let U := D ∩ p ⁻¹' a.source
  have ou : IsOpen U := dp.continuousOn.isOpen_inter_preimage o a.open_source
  have m : x ∈ U := ⟨hx,mem_chart_source _ _⟩
  have df : DifferentiableOn ℂ f U := by
    intro z hz
    have d := ((inCharts (p := z) (q := p x) (mem_chart_source ℂ z) hz.2).mp
      ((dp z hz.1).mdifferentiableAt (o.mem_nhds hz.1))).2
    exact d.differentiableWithinAt
  have af := df.analyticAt (ou.mem_nhds m)
  rcases af.deriv.eventually_eq_zero_or_eventually_ne_zero with c|n
  · obtain ⟨r,t,i⟩ := Metric.eventually_nhds_iff.mp (c.and (ou.eventually_mem m))
    have inc : Metric.ball x r ⊆ U := fun _ h => (i h).2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x t)] with y hy
    refine ⟨_,Metric.isOpen_ball,hy,inc.trans inter_subset_left,Or.inr ?_⟩
    intro z hz
    exact a.injOn (inc hz).2 (inc hy).2 (Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball _ _).isPreconnected (df.mono inc) (fun _ h => (i h).1) hz hy)
  filter_upwards [n,mem_nhdsWithin_of_mem_nhds (ou.mem_nhds m)] with y nz hy
  have inv := (df.analyticAt (ou.mem_nhds hy)).hasStrictDerivAt.eventually_left_inverse nz
  obtain ⟨V,i,v,t⟩ := mem_nhds_iff.mp ((ou.eventually_mem hy).and inv)
  refine ⟨V,v,t,fun _ l => (i l).1.1,Or.inl ?_⟩
  intro z hz w hw e
  have eq : f z = f w := congrArg a e
  have l := (i hz).2
  rw [eq] at l
  exact l.symm.trans (i hw).2

end Quasiconformal.Rings.Branch
end
