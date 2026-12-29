/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section
/-! # Quotient topology from local continuous sections -/

open Set Filter Topology
noncomputable section

namespace Surface.Beltrami

variable {X : Type*} {M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  (f : X → M) (hf : Continuous f)
  (hs : ∀ y : M, ∃ g : M → X, ContinuousAt g y ∧ ∀ᶠ z in 𝓝 y, f (g z) = z)

include hf hs in
/-- A local section at each point suffices to recover the quotient topology.
No global continuous section is required. -/
theorem quotient_of_lifts : IsQuotientMap f := by
  constructor
  · apply isCoinducing_iff.mpr
    intro s
    refine ⟨fun h => isOpen_iff_mem_nhds.mpr ?_, fun h => h.preimage hf⟩
    intro y hy
    obtain ⟨g, hg, he⟩ := hs y
    have hm : g y ∈ f ⁻¹' s := by
      change f (g y) ∈ s
      rwa [he.self_of_nhds]
    have hpre : ∀ᶠ z in 𝓝 y, f (g z) ∈ s := hg.preimage_mem_nhds (h.mem_nhds hm)
    exact (hpre.and he).mono fun z hz => hz.2 ▸ hz.1
  · intro y
    obtain ⟨g, _, he⟩ := hs y
    exact ⟨g y, he.self_of_nhds⟩

include hf hs in
/-- The quotient by equality of images carries its ordinary quotient topology. -/
def quotientHomeo : Quotient (Setoid.ker f) ≃ₜ M :=
  (show IsQuotientMap (⟨f, hf⟩ : C(X, M)) from quotient_of_lifts f hf hs).homeomorph

variable (E : Type) [TopologicalSpace E] [ChartedSpace E M]
  (hc : ∀ y : M, ∃ g : E → X, ContinuousAt g (chartAt E y y) ∧
    ∀ᶠ z in 𝓝 (chartAt E y y), f (g z) = (chartAt E y).symm z)

include hc in
/-- Lifting each preferred inverse chart continuously at its center yields local sections. -/
theorem localSections_of_chartLifts :
    ∀ y : M, ∃ g : M → X, ContinuousAt g y ∧ ∀ᶠ z in 𝓝 y, f (g z) = z := by
  intro y
  obtain ⟨g, hg, he⟩ := hc y
  have hy := (chartAt E y).continuousAt (mem_chart_source E y)
  refine ⟨g ∘ chartAt E y, hg.comp hy, ?_⟩
  filter_upwards [hy.eventually he,
    (chartAt E y).open_source.mem_nhds (mem_chart_source E y)] with z hz hm
  exact hz.trans ((chartAt E y).left_inv hm)

end Surface.Beltrami
