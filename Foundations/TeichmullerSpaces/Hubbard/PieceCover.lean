/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.CutGraph

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]
  {p : X}

theorem pieces_cover (nz : ∃ x, x ∉ q.zeroLocus) :
    (⋃ Y ∈ piecesOf q, closure Y) = univ := by
  have e := (regular_part (singularSet_finite nz) isOpen_univ).1
  rw [closure_univ] at e
  apply eq_univ_of_univ_subset
  rw [← e]
  refine closure_minimal ?_ ((finite_pieces nz).isClosed_biUnion fun _ _ => isClosed_closure)
  intro x hx
  have xr : x ∉ singularSet q := hx.2
  obtain ⟨_,V,_,g,_,vo,_,v0,_,g0,_,_,_,_,_,ng,_⟩ := regular_local_development xr
  have sub : (cutSet q)ᶜ ⊆ ⋃ Y ∈ piecesOf q, closure Y :=
    fun y hy => mem_iUnion₂.mpr ⟨_,⟨y,hy,rfl⟩,subset_closure (mem_connectedComponentIn hy)⟩
  apply (closure_minimal sub ((finite_pieces nz).isClosed_biUnion fun _ _ => isClosed_closure))
  apply mem_closure_iff_nhds.mpr
  intro N hn
  have ct := ng.hol.continuousOn.continuousAt (vo.mem_nhds v0)
  rw [← g0] at hn
  have t : Tendsto (xy 0) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
    have c : Continuous (xy 0) := by unfold xy; fun_prop
    simpa [xy] using (c.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨y,hy,yn,ly⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioi 0 from self_mem_nhdsWithin).and
    (t.eventually ((show ∀ᶠ w in 𝓝 (0:ℂ), g w ∈ N from ct hn).and (cut_level nz vo ng v0)))).exists
  exact ⟨_,yn,fun m => (show 0 < y from hy).ne' (by simpa [xy] using ly m)⟩

def HasLoop (q : QuadraticDifferential P) (p : X) : Prop :=
  ∃ (A : Transversal (opposite q)) (T : ℝ), 0 < T ∧
    (∀ t ∈ Icc 0 T, xy t 0 ∈ horizontalDomain A) ∧
    horizontalDevelopment A (xy 0 0) = p ∧ horizontalDevelopment A (xy T 0) = p

theorem compact_iff_loop (a : q.area univ = 1) (pr : p ∉ singularSet q) :
    IsCompact (horizontalLeaf q p) ↔ HasLoop q p := by
  constructor
  · intro kc
    obtain ⟨A,_,ha,_,ea,_,_⟩ := regular_pair pr
    have op := horizontalDomain_open A
    have nf := horizontalDevelopment_natural A
    rcases section_continuation_dichotomy
      (coefficient_nonzero_of_area ((opposite_area q univ).trans a)) A
      (x := -(0:ℝ)) (by simpa using ha) with inf|⟨T,tp,w,ws,seg,lim⟩
    · have run (t : ℝ) (ht : 0 ≤ t) := (horizontal_domain_at A t 0).mpr (inf t ht)
      obtain ⟨t,h,e⟩ := isolated_ray_period (coefficient_nonzero_of_area a) op nf run
        (by rw [ea,kc.isClosed.closure_eq,sdiff_self]; exact empty_subset _)
      exact ⟨A,t,h,fun _ m => run _ m.1,ea,e.symm.trans ea⟩
    rw [singularSet_opposite] at ws
    exfalso
    apply disjoint_left.mp (leaf_regular pr) _ ws
    apply kc.isClosed.mem_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds tp)] with t ht th
    rw [← horizontal_at]
    exact sat_run (leaf_sat _) op nf (le_of_lt th)
      (fun u hu => (horizontal_domain_at A u 0).mpr (seg u ⟨hu.1,hu.2.trans_lt ht⟩))
      (by rw [ea]; exact leaf_self _ _)
  · rintro ⟨A,T,tp,seg,ea,eb⟩
    rw [← ea]
    exact compact_loop (horizontalDomain_open A) (horizontalDevelopment_natural A) tp seg (ea.trans eb.symm)
end Teichmuller.Hubbard
