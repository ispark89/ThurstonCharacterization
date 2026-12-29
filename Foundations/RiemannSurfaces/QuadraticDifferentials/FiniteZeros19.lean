/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FlatPresentation
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.DiscreteSubset

@[expose] public section
open Surface.FiniteType
open Set Filter Topology
noncomputable section
namespace Surface.FiniteType.QuadraticDifferential
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}
  (q : QuadraticDifferential P)

/-- In the zero extension convention this includes all marked points. -/
def zeroLocus : Set X :=
  {x | ∀ e : Coordinate X, x ∈ e.val.source → q.coeff e (e.val x) = 0}

theorem at_chart (e : Coordinate X) {x : X} (h : x ∈ e.val.source) :
    x ∈ q.zeroLocus ↔ q.coeff e (e.val x) = 0 := by
  refine ⟨fun a => a e h,?_⟩
  intro eq f hf
  by_cases hx : x ∈ P
  · exact q.zero_off f _ (.inr (by rwa [f.val.left_inv hf]))
  rw [q.overlap f e x hf h hx,eq,zero_mul]

private theorem split_at (x : X) :
    x ∈ interior q.zeroLocus ∨ ∀ᶠ y in 𝓝[≠] x, y ∉ q.zeroLocus := by
  let e : Coordinate X := ⟨chartAt ℂ x,chart_mem_atlas _ _⟩
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have up : Tendsto e.val (𝓝[≠] x) (𝓝[≠] (e.val x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(e.val.continuousAt hx).tendsto.mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [eventually_mem_nhdsWithin,
      (e.val.open_source.eventually_mem hx).filter_mono nhdsWithin_le_nhds] with y ne hy
    exact fun h => ne (e.val.injOn hy hx h)
  have src := e.val.open_source.eventually_mem hx
  by_cases hp : x ∈ P
  · obtain ⟨u,an,hu⟩ := q.simple e _ (e.val.map_source hx) (by rwa [e.val.left_inv hx])
    rcases an.eventually_eq_zero_or_eventually_ne_zero with h|h
    · left
      have a : ∀ᶠ y in 𝓝[≠] x, y ∈ q.zeroLocus := by
        filter_upwards [src.filter_mono nhdsWithin_le_nhds,up.eventually hu,
          up.eventually (h.filter_mono nhdsWithin_le_nhds),eventually_mem_nhdsWithin]
            with y hy t z ne
        exact (q.at_chart e hy).mpr ((mul_eq_zero.mp (t.trans z)).resolve_left
          (sub_ne_zero.mpr (fun b => ne (e.val.injOn hy hx b))))
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [eventually_nhdsWithin_iff.mp a] with y hy
      by_cases b : y = x
      · subst y
        exact (q.at_chart e hx).mpr (q.zero_off e _ (.inr (by rwa [e.val.left_inv hx])))
      exact hy b
    right
    filter_upwards [src.filter_mono nhdsWithin_le_nhds,up.eventually hu,up.eventually h]
      with y hy t z
    exact fun m => z (t.symm.trans (by rw [(q.at_chart e hy).mp m,mul_zero]))
  have an := q.analytic e _ (e.val.map_source hx) (by rwa [e.val.left_inv hx])
  rcases an.eventually_eq_zero_or_eventually_ne_zero with h|h
  · left
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [src,(e.val.continuousAt hx).eventually h] with y hy z
    exact (q.at_chart e hy).mpr z
  right
  filter_upwards [src.filter_mono nhdsWithin_le_nhds,up.eventually h] with y hy z
  exact fun m => z ((q.at_chart e hy).mp m)

theorem finite_zeros [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (nonzero : ∃ x, x ∉ q.zeroLocus) : q.zeroLocus.Finite := by
  have closed : IsClosed (interior q.zeroLocus) := by
    apply isClosed_of_closure_subset
    intro x hx
    rcases q.split_at x with i|e
    · exact i
    by_contra h
    have u : ∀ᶠ y in 𝓝 x, y ∉ interior q.zeroLocus := by
      filter_upwards [eventually_nhdsWithin_iff.mp e] with y hy
      by_cases b : y = x
      · rwa [b]
      exact fun t => hy b (interior_subset t)
    exact (mem_closure_iff_frequently.mp hx) u
  have no (x : X) : x ∉ interior q.zeroLocus := by
    obtain ⟨y,hy⟩ := nonzero
    intro hx
    have a := (show IsClopen (interior q.zeroLocus) from ⟨closed,isOpen_interior⟩).eq_univ ⟨x,hx⟩
    exact hy (interior_subset (a.symm ▸ mem_univ y))
  have s : ∀ᶠ x in codiscrete X, x ∉ q.zeroLocus :=
    eventually_codiscrete_iff_forall_eventually_nhdsNE.mpr fun x => (q.split_at x).resolve_left (no x)
  simpa [codiscrete_eq_cofinite,eventually_cofinite] using s

end Surface.FiniteType.QuadraticDifferential
end
