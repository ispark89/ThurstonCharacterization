/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Distortion

@[expose] public section
open Surface Surface.FiniteType
/-! # Local holomorphic lifts on a strip

A continuous lift through a finite holomorphic map of Riemann surfaces
is holomorphic, even at branch points. No injectivity of the lift is
required. In a chart the composite is either locally constant or has
isolated fibers, so the punctured inverse argument applies in the latter case.
-/
open Thurston Set Filter Topology
open scoped Manifold ContDiff
namespace RiemannSurface.Cylinders

variable {X Z : Type} [TopologicalSpace X] [T1Space X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

/-- Continuous lifts through finite holomorphic maps on a plane domain. -/
theorem lift_on_open {T : X → Z} (t : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T)
    (fin : ∀ y, (T ⁻¹' {y}).Finite) {U : Set ℂ} (ho : IsOpen U) {v : ℂ → X}
    (c : ContinuousOn v U) (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (T ∘ v) U) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) v U := by
  let : IsManifold 𝓘(ℂ) 1 Z := IsManifold.of_le (n := ω) le_top
  intro x hx
  let a := chartAt ℂ (v x)
  let b := chartAt ℂ (T (v x))
  let f := a ∘ v
  let g := b ∘ T ∘ a.symm
  have ax : v x ∈ a.source := mem_chart_source _ _
  have bx : T (v x) ∈ b.source := mem_chart_source _ _
  have cv : ContinuousAt v x := c.continuousAt (ho.mem_nhds hx)
  have av : ∀ᶠ z in 𝓝 x, v z ∈ a.source := cv.eventually (a.open_source.mem_nhds ax)
  have bv : ∀ᶠ z in 𝓝 x, T (v z) ∈ b.source :=
    ((t _).continuousAt.comp cv).eventually (b.open_source.mem_nhds bx)
  have ev : g ∘ f =ᶠ[𝓝 x] b ∘ T ∘ v := by
    filter_upwards [av] with z hz
    simp only [f,g,Function.comp_apply,a.left_inv hz]
  have ag : AnalyticAt ℂ g (f x) := analyticInCharts t ax bx
  have hcomp : AnalyticAt ℂ (g ∘ f) x := by
    apply AnalyticAt.congr _ ev.symm
    apply analyticAt_of_eventually_diff
    filter_upwards [ho.mem_nhds hx,bv] with z hz hb
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ)) _).mdifferentiableAt hb).comp z
        (hol.mdifferentiableAt (ho.mem_nhds hz)))
  have af : AnalyticAt ℂ f x := by
    rcases hcomp.eventually_eq_or_eventually_ne
      (analyticAt_const (v := g (f x))) with he|hne
    · have away : (T ⁻¹' {T (v x)} \ {v x})ᶜ ∈ 𝓝 (v x) :=
        (fin _).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
      apply (analyticAt_const (v := f x)).congr
      filter_upwards [he, ev, bv, cv.eventually away] with z hz ez hb hn
      have eq : b (T (v z)) = b (T (v x)) :=
        ez.symm.trans (hz.trans ev.self_of_nhds)
      have eq' : v z = v x := by_contra fun ne => hn ⟨b.injOn hb bx eq,ne⟩
      exact congrArg a eq'.symm
    · apply analyticAt_lift _ ag hcomp hne
      filter_upwards [av, ho.mem_nhds hx] with z hz hu
      exact (a.continuousAt hz).comp (c.continuousAt (ho.mem_nhds hu))
  apply MDifferentiableAt.mdifferentiableWithinAt
  exact (inCharts (f := v) (p := x) (q := v x) (mem_chart_source _ _) ax).mpr
    ⟨cv,af.differentiableAt⟩

end RiemannSurface.Cylinders
