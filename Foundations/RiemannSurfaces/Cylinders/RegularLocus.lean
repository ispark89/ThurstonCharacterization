/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Distortion

@[expose] public section
open Surface Surface.FiniteType
/-! # Extension from the regular locus of a finite holomorphic map

Finiteness of each fiber rules out local constancy. The critical set is
locally discrete, even on a noncompact surface. An additional finite set
of exceptional points causes no change to the punctured-neighborhood proof.
-/
open Thurston Set Filter Topology
open scoped Manifold ContDiff

namespace RiemannSurface.Cylinders

variable {X Z V U : Type} [TopologicalSpace X] [T1Space X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  [TopologicalSpace V] [ChartedSpace ℂ V] [IsManifold 𝓘(ℂ) ω V]
  [TopologicalSpace U] [ChartedSpace ℂ U] [IsManifold 𝓘(ℂ) ω U]

private theorem chart_punctured {T : Type} [TopologicalSpace T]
    {a : OpenPartialHomeomorph T ℂ} {x : T} (hx : x ∈ a.source) :
    Tendsto a.symm (𝓝[≠] a x) (𝓝[≠] x) := by
  have ht : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
    simpa only [a.left_inv hx] using (a.continuousAt_symm (a.map_source hx)).tendsto
  refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (a.open_target.mem_nhds (a.map_source hx)),
    self_mem_nhdsWithin] with z hz ne
  exact fun he => ne ((a.right_inv hz).symm.trans (congrArg a he))

/-- The regular points fill a punctured neighborhood of every point. -/
theorem eventually_injective_sheet {R : X → Z} (r : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R)
    (fin : ∀ w, (R ⁻¹' {w}).Finite) (x : X) :
    ∀ᶠ y in 𝓝[≠] x, ∃ D : Set X, IsOpen D ∧ y ∈ D ∧ InjOn R D := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (R x)
  let f := b ∘ R ∘ a.symm
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : R x ∈ b.source := mem_chart_source _ _
  have af : AnalyticAt ℂ f (a x) := analyticInCharts r ax bx
  have away : ∀ᶠ w in 𝓝[≠] a x, f w ≠ f (a x) := by
    have ht := chart_punctured ax
    have off : ∀ᶠ y in 𝓝[≠] x, y ∉ R ⁻¹' {R x} :=
      (fin _).eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite _)
    have inside := (r x).continuousAt.eventually (b.open_source.mem_nhds bx)
    filter_upwards [ht.eventually off, ht.eventually (inside.filter_mono nhdsWithin_le_nhds)]
      with w h hw
    intro eq
    simp only [f, Function.comp_apply, a.left_inv ax] at eq
    exact h (b.injOn hw bx eq)
  have nonzero : ∀ᶠ w in 𝓝[≠] a x, deriv f w ≠ 0 := by
    rcases af.deriv.eventually_eq_zero_or_eventually_ne_zero with hz | hz
    · obtain ⟨d,hd,ball⟩ := Metric.eventually_nhds_iff.mp (hz.and af.eventually_analyticAt)
      obtain ⟨w,ne,hw⟩ := (away.and (eventually_mem_set.mpr
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hd)))).exists
      exact False.elim (ne (Metric.isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball _ _).isPreconnected
        (fun _ h => (ball h).2.differentiableAt.differentiableWithinAt)
        (fun _ h => (ball h).1) hw (Metric.mem_ball_self hd)))
    exact hz
  have ht : Tendsto a (𝓝[≠] x) (𝓝[≠] a x) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(a.continuousAt ax).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (a.open_source.mem_nhds ax),
      self_mem_nhdsWithin] with y hy ne
    exact fun he => ne (a.injOn hy ax he)
  filter_upwards [ht.eventually nonzero, ht.eventually
    (af.eventually_analyticAt.filter_mono nhdsWithin_le_nhds),
    mem_nhdsWithin_of_mem_nhds (a.open_source.mem_nhds ax)] with y nz ga ay
  have inv := ga.hasStrictDerivAt.eventually_left_inverse nz
  obtain ⟨D,sub,op,yd⟩ := mem_nhds_iff.mp
    ((a.open_source.eventually_mem ay).and ((a.continuousAt ay).eventually inv))
  refine ⟨D,op,yd,?_⟩
  intro t dt u du e
  obtain ⟨at',et⟩ := sub dt
  obtain ⟨au,eu⟩ := sub du
  have fe : f (a t) = f (a u) := by simp only [f,Function.comp_apply,a.left_inv at',a.left_inv au,e]
  apply a.injOn at' au
  rw [fe] at et
  exact et.symm.trans eu

/-- Removability in source and target coordinates. -/
theorem removable_at {g : V → U} {y : V} (c : ContinuousAt g y)
    (reg : ∀ᶠ z in 𝓝[≠] y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y := by
  let a := chartAt ℂ y
  let b := chartAt ℂ (g y)
  let f := b ∘ g ∘ a.symm
  have ay : y ∈ a.source := mem_chart_source _ _
  have by' : g y ∈ b.source := mem_chart_source _ _
  have cf : ContinuousAt f (a y) := by
    have cb : ContinuousAt (b ∘ g) (a.symm (a y)) := by
      rw [a.left_inv ay]
      exact (b.continuousAt by').comp c
    exact cb.comp (a.continuousAt_symm (a.map_source ay))
  have df : ∀ᶠ w in 𝓝[≠] a y, DifferentiableAt ℂ f w := by
    have ht := chart_punctured ay
    have inside := c.eventually (b.open_source.mem_nhds by')
    filter_upwards [ht.eventually reg, ht.eventually (inside.filter_mono nhdsWithin_le_nhds),
      mem_nhdsWithin_of_mem_nhds (a.open_target.mem_nhds (a.map_source ay))] with w dw bw aw
    have d := ((inCharts (f := g) (p := y) (q := g y) (a.map_target aw) bw).mp dw).2
    rwa [show chartAt ℂ y (a.symm w) = w from a.right_inv aw] at d
  obtain ⟨D,hD,hreg⟩ := (eventually_nhdsWithin_iff.mp df).exists_mem
  have hol : DifferentiableOn ℂ f D :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hD).mp
      ⟨fun w hw => (hreg w hw.1 hw.2).differentiableWithinAt, cf⟩
  exact (inCharts (f := g) (p := y) (q := g y) ay by').mpr ⟨c,hol.differentiableAt hD⟩

/-- Holomorphy on the transported regular locus outside a finite set suffices. -/
theorem extend_regular {R : X → Z} (r : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R)
    (fin : ∀ w, (R ⁻¹' {w}).Finite) (v : X ≃ₜ V) {g : V → U} (c : Continuous g)
    (reg : ∀ᶠ x in cofinite, (∃ D : Set X, IsOpen D ∧ x ∈ D ∧ InjOn R D) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (v x)) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
  intro y
  apply removable_at c.continuousAt
  have ht : Tendsto v.symm (𝓝[≠] y) (𝓝[≠] v.symm y) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨v.symm.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ ne eq => ne (v.symm.injective eq)⟩
  filter_upwards [ht.eventually (reg.filter_mono (nhdsNE_le_cofinite _)),
    ht.eventually (eventually_injective_sheet r fin _)] with z hz sheet
  simpa only [Homeomorph.apply_symm_apply] using hz sheet

end RiemannSurface.Cylinders
