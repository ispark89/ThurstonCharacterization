/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.MotionTheorem

@[expose] public section

open Set Filter Topology
open scoped Manifold ContDiff
noncomputable section

namespace Surface.Beltrami

variable (E : Type) [NormedAddCommGroup E]
  {X : Type*} {M : Type*} [TopologicalSpace X] [TopologicalSpace M] [ChartedSpace E M]
  (e : X ≃ₜ M)

/-- Transport the entire atlas. The preferred chart at x is the chart at e x
precomposed with the comparison homeomorphism. -/
@[instance_reducible] def transferCharts : ChartedSpace E X where
  atlas := e.transOpenPartialHomeomorph '' atlas E M
  chartAt x := e.transOpenPartialHomeomorph (chartAt E (e x))
  mem_chart_source x := mem_chart_source E (e x)
  chart_mem_atlas x := ⟨_, chart_mem_atlas E (e x), rfl⟩

variable [NormedSpace ℂ E]

/-- The coordinate changes of the transported atlas are exactly the old ones. -/
theorem transferManifold [IsManifold 𝓘(ℂ, E) ω M] :
    letI := transferCharts E e
    IsManifold 𝓘(ℂ, E) ω X := by
  let := transferCharts E e
  refine { compatible := ?_ }
  rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  rw [Homeomorph.transOpenPartialHomeomorph_symm_trans]
  exact (contDiffGroupoid ω 𝓘(ℂ, E)).compatible hu hv

theorem transferMDiff :
    letI := transferCharts E e
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) e := by
  let := transferCharts E e
  intro x
  rw [mdifferentiableAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  have h : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x e =
      writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) (e x) (id : M → M) := by
    ext z
    change chartAt E (e x) (e (e.symm ((chartAt E (e x)).symm z))) =
      chartAt E (e x) ((chartAt E (e x)).symm z)
    rw [e.apply_symm_apply]
  rw [h]
  exact ((mdifferentiableAt_iff (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E)) id (e x)).mp mdifferentiableAt_id).2

theorem transferMDiff_symm :
    letI := transferCharts E e
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm := by
  let := transferCharts E e
  intro y
  rw [mdifferentiableAt_iff]
  refine ⟨e.symm.continuous.continuousAt, ?_⟩
  have h : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) y e.symm =
      writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) y (id : M → M) := by
    ext z
    change chartAt E (e (e.symm y)) (e (e.symm ((chartAt E y).symm z))) =
      chartAt E y ((chartAt E y).symm z)
    rw [e.apply_symm_apply, e.apply_symm_apply]
  rw [h]
  exact ((mdifferentiableAt_iff (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E)) id y).mp mdifferentiableAt_id).2

end Surface.Beltrami
