/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Coordinates
public import TeichmullerSpace.Uniqueness

@[expose] public section

/-! # An analytic atlas for the pullback complex structure -/

open Surface Topology Filter Set
open scoped Manifold ContDiff
namespace Thurston

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Local holomorphicity tested against each target coordinate. No complex
structure is required yet on S. -/
def Adapted (g : S → X) (a : OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ x ∈ a.source, ∀ q : X, g x ∈ (chartAt ℂ q).source →
    AnalyticAt ℂ (chartAt ℂ q ∘ g ∘ a.symm) (a x)

theorem adapted_of_power [IsManifold 𝓘(ℂ) ω X] {g : S → X} {a : OpenPartialHomeomorph S ℂ}
    (q : X) (d : ℕ) (h : ∀ x ∈ a.source, g x ∈ (chartAt ℂ q).source ∧
      chartAt ℂ q (g x) = (a x)^d + chartAt ℂ q q) : Adapted g a := by
  intro x hx r hr
  let b := chartAt ℂ q
  let c := chartAt ℂ r
  let p := fun z : ℂ => z^d + b q
  have hp : AnalyticAt ℂ p (a x) := by unfold p; fun_prop
  have tr : AnalyticAt ℂ (c ∘ b.symm) (p (a x)) := by
    have he : p (a x) = b (g x) := (h x hx).2.symm
    rw [he]
    exact analyticInCharts (f := id) (p := q) (q := r) (x := g x)
      mdifferentiable_id (h x hx).1 hr
  apply (tr.comp hp).congr
  filter_upwards [a.open_target.mem_nhds (a.map_source hx)] with z hz
  obtain ⟨hs, he⟩ := h _ (a.map_target hz)
  have eq : b (g (a.symm z)) = p z := by rw [a.right_inv hz] at he; exact he
  change c (b.symm (p z)) = c (g (a.symm z))
  rw [← eq, b.left_inv hs]

theorem Adapted.transition [T1Space S] {g : S → X}
    (cg : Continuous g) (fin : ∀ q, (g ⁻¹' {q}).Finite)
    {a b : OpenPartialHomeomorph S ℂ} (ha : Adapted g a) (hb : Adapted g b) :
    AnalyticOnNhd ℂ (a.symm.trans b) (a.symm.trans b).source := by
  intro z hz
  let x := a.symm z
  have az : z ∈ a.target := hz.1
  have bx : x ∈ b.source := hz.2
  let c := chartAt ℂ (g x)
  have cx : g x ∈ c.source := mem_chart_source _ _
  let H := a.symm.trans b
  let G := c ∘ g ∘ b.symm
  have ta : Tendsto a.symm (𝓝 z) (𝓝 x) := (a.continuousAt_symm az).tendsto
  have he : G ∘ H =ᶠ[𝓝 z] c ∘ g ∘ a.symm := by
    filter_upwards [ta (b.open_source.mem_nhds bx)] with y hy
    change c (g (b.symm (b (a.symm y)))) = _
    rw [b.left_inv hy]
    rfl
  apply analyticAt_lift (g := G)
  · exact (H.open_source.eventually_mem hz).mono fun _ h => H.continuousAt h
  · exact hb x bx (g x) cx
  · have d := ha x (a.map_target az) (g x) cx
    rw [show a x = z from a.right_inv az] at d
    exact d.congr he.symm
  · have away : (g ⁻¹' {g x} \ {x})ᶜ ∈ 𝓝 x :=
      (fin (g x)).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
      nhdsWithin_le_nhds (a.open_target.mem_nhds az), nhdsWithin_le_nhds (ta away),
      nhdsWithin_le_nhds ((cg.continuousAt.tendsto.comp ta) (c.open_source.mem_nhds cx))]
      with y hy ey ay hs cy
    intro eq
    have e : c (g (a.symm y)) = c (g x) := ey.symm.trans (eq.trans he.self_of_nhds)
    apply hs
    refine ⟨c.injOn cy cx e, fun hh => hy ?_⟩
    exact a.symm.injOn ay az hh

variable [ChartedSpace Plane S]

theorem exists_adapted [IsManifold 𝓘(ℂ) ω X] (F : ThurstonMap S)
    (m : S ≃ₜ X) (hm : IsOrientationPreservingMarking m) (x : S) :
    ∃ a : OpenPartialHomeomorph S ℂ, x ∈ a.source ∧ OrientedChart a ∧ Adapted (m ∘ F.f) a := by
  let q := m (F.f x)
  let b := chartAt ℂ q
  let c := m.toOpenPartialHomeomorph.trans b
  have hc : OrientedChart c := (marking_iff _).mp hm b (chart_mem_atlas _ _)
  let j := c.trans (Homeomorph.addRight (-(b q))).toOpenPartialHomeomorph
  have hx : F.f x ∈ j.source := ⟨⟨trivial, mem_chart_source ℂ q⟩, trivial⟩
  have hz : j (F.f x) = 0 := add_neg_cancel (b q)
  obtain ⟨a, ha, ho, he⟩ := adaptPower (F.model x) j (oriented_translate c hc (b q)) hx hz
  refine ⟨a, ha, ho, adapted_of_power q (F.localDegree x) ?_⟩
  intro y hy
  obtain ⟨hs, e⟩ := he y hy
  exact ⟨hs.1.2, sub_eq_iff_eq_add.mp e⟩

end Thurston
