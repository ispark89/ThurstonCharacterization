/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.PeriodLocus

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {T : ℝ} {p : X} {D : Set ℂ} {f : ℂ → X}
  [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]
local notation "F" => horizontalDevelopment
local notation "Dom" => horizontalDomain

omit [SecondCountableTopology X] in
theorem full_side (a : q.area univ = 1) (pr : p ∉ singularSet q) (pc : p ∉ cutSet q) :
    ∃ A : Transversal (opposite q), F A (xy 0 0) = p ∧ ∀ t ≥ 0, xy t 0 ∈ Dom A := by
  obtain ⟨A,B,ha,hb,ea,eb,g⟩ := regular_pair pr
  have dich (R : Transversal (opposite q)) (h : 0 ∈ Ioo R.l R.r) :
      (∀ t ≥ 0, xy t 0 ∈ Dom R) ∨ ∃ t z, EndsAt R t z := by
    rcases section_continuation_dichotomy
      (coefficient_nonzero_of_area ((opposite_area q univ).trans a)) R
      (x := -(0:ℝ)) (by simpa using h) with inf|⟨T,tp,w,ws,seg,lim⟩
    · exact Or.inl fun t ht => (horizontal_domain_at R t 0).mpr (inf t ht)
    rw [singularSet_opposite] at ws
    exact Or.inr ⟨T,w,tp,ws,fun t ht => (horizontal_domain_at R t 0).mpr (seg t ht),
      by simpa only [horizontal_at] using lim⟩
  rcases dich A ha with inf|⟨t,z,e⟩
  · exact ⟨A,ea,inf⟩
  rcases dich B hb with inf|⟨s,w,d⟩
  · exact ⟨B,eb,inf⟩
  obtain ⟨le,_,cr⟩ := double_trace e d g
  rw [ea] at le
  exact (pc (mem_iUnion₂.mpr ⟨_,cr,subset_closure (le ▸ leaf_self q p)⟩)).elim

omit [SecondCountableTopology X] in
theorem period_limit (a : q.area univ = 1) (tp : 0 < T)
    (pr : p ∉ singularSet q) (pc : p ∉ cutSet q) (cl : p ∈ closure (periodSet q T)) :
    p ∈ periodSet q T ∧ HasLoop q p := by
  obtain ⟨A,ea,inf⟩ := full_side a pr pc
  have op := horizontalDomain_open A
  have nf := horizontalDevelopment_natural A
  have seg (t : ℝ) (ht : t ∈ Icc 0 T) : (0:ℂ)+(t:ℂ) ∈ Dom A := by simpa [xy] using inf t ht.1
  have st : F A 0 = p := by simpa [xy] using ea
  have en : F A ((0:ℂ)+T) = p := by
    by_contra bad
    obtain ⟨U,V,uo,vo,m,n,d⟩ := t2_separation bad
    have ct : ContinuousAt (fun z : ℂ => F A (z+T)) 0 :=
      ContinuousAt.comp (f := fun z : ℂ => z+(T:ℂ)) (g := F A) (x := (0:ℂ)) (nf.hol.continuousOn.continuousAt (op.mem_nhds (seg T ⟨tp.le,le_rfl⟩))) (by fun_prop)
    have zd : (0:ℂ) ∈ Dom A := by simpa using seg 0 ⟨le_rfl,tp.le⟩
    have h : (periodSet q T)ᶜ ∈ 𝓝 p := by
      rw [← st,← nf.map_nhds op zd,Filter.mem_map]
      filter_upwards [seg_near op seg,ct (uo.mem_nhds m),
        nf.hol.continuousOn.continuousAt (op.mem_nhds zd) (vo.mem_nhds (st.symm ▸ n))] with z sz zu zv
      intro e
      exact disjoint_left.mp d zu (show F A (z+T) ∈ V by rw [period_hit tp op nf sz e]; exact zv)
    obtain ⟨x,xn,xm⟩ := mem_closure_iff_nhds.mp cl _ h
    exact xn xm
  exact ⟨⟨_,_,0,op,nf,seg,st,en⟩,A,T,tp,fun _ h => inf _ h.1,ea,by simpa [xy] using en⟩

theorem periodic_piece (a : q.area univ = 1) {Y : Set X} (hy : Y ∈ piecesOf q)
    (py : p ∈ Y) (pr : p ∉ singularSet q) (kc : IsCompact (horizontalLeaf q p)) :
    ∃ T > 0, ∀ x ∈ Y, x ∉ singularSet q → x ∈ periodSet q T ∧ HasLoop q x := by
  obtain ⟨A,T,tp,seg,ea,eb⟩ := (compact_iff_loop a pr).mp kc
  have pm : p ∈ periodSet q T := ⟨_,_,0,horizontalDomain_open A,horizontalDevelopment_natural A,
    fun t ht => by simpa [xy] using seg t ht,by simpa [xy] using ea,by simpa [xy] using eb⟩
  obtain ⟨u,hu,rfl⟩ := hy
  have nz := coefficient_nonzero_of_area a
  let C := connectedComponentIn (cutSet q)ᶜ u
  have conn := (regular_part (singularSet_finite nz) (cut_frontier nz u).1).2
    isPreconnected_connectedComponentIn
  have loc (x : X) (hx : x ∈ C \ singularSet q) :
      ∀ᶠ y in 𝓝[C \ singularSet q] x, x ∈ periodSet q T ↔ y ∈ periodSet q T := by
    by_cases m : x ∈ periodSet q T
    · filter_upwards [mem_nhdsWithin_of_mem_nhds ((period_open q tp).mem_nhds m)] with y n
      exact iff_of_true m n
    have n : x ∉ closure (periodSet q T) :=
      fun h => m (period_limit a tp hx.2 (connectedComponentIn_subset _ _ hx.1) h).1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds n)] with y z
    exact iff_of_false m (fun h => z (subset_closure h))
  refine ⟨T,tp,?_⟩
  intro x hx xr
  have m := (conn.induction₂ (fun x y => x ∈ periodSet q T ↔ y ∈ periodSet q T)
    loc (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ⟨py,pr⟩ ⟨hx,xr⟩).mp pm
  exact period_limit a tp xr (connectedComponentIn_subset _ _ hx) (subset_closure m)
end Teichmuller.Hubbard
