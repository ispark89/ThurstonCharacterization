/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Covering.SurfaceLiftedCurves

@[expose] public section
open Surface.Curves
/-! # Local finiteness of the distinct lifts of an embedded circle -/
open Set Function Topology
noncomputable section
namespace Surface.Covering

/-- The set of distinct lifted traces which meet a compact set is finite.
In particular, the indexing set of lifts itself need not be finite. -/
theorem _root_.Surface.Curves.Simple.finite_lift_traces {S T ι : Type} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace T] {p : T → S} (cov : IsCoveringMap p)
    {f : ℝ → S} (hf : Simple f) (L : ι → ℝ → T)
    (cont : ∀ i, Continuous (L i)) (proj : ∀ i t, p (L i t) = f t)
    {K : Set T} (kc : IsCompact K) :
    {A : Set T | A ∈ range (fun i => range (L i)) ∧ (A ∩ K).Nonempty}.Finite := by
  classical
  let traces (W : Set T) := {A : Set T | A ∈ range (fun i => range (L i)) ∧ (A ∩ W).Nonempty}
  have local' (z : T) : ∃ W, IsOpen W ∧ z ∈ W ∧ (traces W).Subsingleton := by
    by_cases hz : p z ∈ range f
    · obtain ⟨s,hs⟩ := hz
      obtain ⟨W,wo,zw,step⟩ := hf.lift_local_interval_uniform cov hs.symm isOpen_univ (mem_univ _)
      refine ⟨W,wo,zw,?_⟩
      rintro A ⟨⟨i,rfl⟩,x,⟨t,rfl⟩,hx⟩ B ⟨⟨j,rfl⟩,y,⟨r,rfl⟩,hy⟩
      obtain ⟨_,_,n,_,hn⟩ := step (L i) (cont i) (proj i) t hx
      obtain ⟨_,_,m,_,hm⟩ := step (L j) (cont j) (proj j) r hy
      exact (hf.lift_ranges_equal_or_disjoint cov (cont i) (cont j) (proj i) (proj j)).resolve_right
        (fun h => disjoint_left.mp h ⟨s+n,hn⟩ ⟨s+m,hm⟩)
    · have cl : IsClosed (range f) := (isCompact_iff_compactSpace.mpr hf.circle.some.symm.compactSpace).isClosed
      refine ⟨p ⁻¹' (range f)ᶜ,cl.isOpen_compl.preimage cov.continuous,hz,?_⟩
      rintro A ⟨⟨i,rfl⟩,x,⟨t,rfl⟩,hx⟩
      exact (hx ⟨t,(proj i t).symm⟩).elim
  choose W wo wz wf using local'
  obtain ⟨J,cover⟩ := kc.elim_finite_subcover W wo (fun z _ => mem_iUnion.mpr ⟨z,wz z⟩)
  have fin : (⋃ z ∈ (J : Set T), traces (W z)).Finite :=
    J.finite_toSet.biUnion (fun z _ => (wf z).finite)
  apply fin.subset
  rintro A ⟨ha,x,xa,xk⟩
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (cover xk)
  exact mem_iUnion₂.mpr ⟨z,hz,ha,x,xa,hxz⟩

end Surface.Covering
end
