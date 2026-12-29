/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GlobalPieces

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
  [MeasurableSpace X] [BorelSpace X] (C : StretchAtlas q h pos) (a : q.area univ = 1)
open RiemannSurface.Flat.Mesh

include a
/-- Local containment in the two coordinate axes implies zero flat area.
No measurability assumption on the aligned set is needed. -/
theorem aligned_null {B : Set X} (al : Aligned q id B) : C.sourceArea B = 0 := by
  have null := C.source_singular_null (singularSet_finite (coefficient_nonzero_of_area a))
  have one (p : ↥((singularSet q)ᶜ : Set X)) : ∃ U : Set X, IsOpen U ∧ p.val ∈ U ∧ C.sourceArea (U ∩ B) = 0 := by
    obtain ⟨_,V,_,g,_,vo,_,v0,_,g0,_,_,_,inv,_,ng,_⟩ := regular_local_development p.property
    have ev := al vo ng.hol.continuousOn ng 0 v0
    let A := g '' (V ∩ Complex.re ⁻¹' {0})
    let D := g '' (V ∩ Complex.im ⁻¹' {0})
    have an : C.sourceArea A = 0 := by
      have vert : volume (Complex.re ⁻¹' {0}) = 0 := by
        have eq : Complex.re ⁻¹' {0} = measurableEquivRealProd ⁻¹' ({0} ×ˢ (univ : Set ℝ)) := by
          ext z
          exact ⟨fun hz => ⟨hz,trivial⟩,fun hz => hz.1⟩
        rw [eq,volume_preserving_equiv_real_prod.measure_preimage
          ((measurableSet_singleton (0:ℝ)).prod MeasurableSet.univ).nullMeasurableSet,
          Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
      unfold A
      rw [C.source_natural vo ng inv.injOn inter_subset_left
        (vo.measurableSet.inter ((measurableSet_singleton _).preimage continuous_re.measurable))]
      exact measure_mono_null inter_subset_right vert
    have dn : C.sourceArea D = 0 := cut_lines_null (finite_singleton _) vo ng C
    have n : {x | x ∈ B → x ∈ A ∪ D} ∈ 𝓝 p.val := by
      rw [← g0,← ng.map_nhds vo v0,Filter.mem_map]
      filter_upwards [ev,vo.mem_nhds v0] with z hz zv zm
      rcases hz zm with er|ei
      · exact Or.inl ⟨z,⟨zv,by simpa using er⟩,rfl⟩
      exact Or.inr ⟨z,⟨zv,by simpa using ei⟩,rfl⟩
    obtain ⟨U,sub,op,pu⟩ := mem_nhds_iff.mp n
    exact ⟨U,op,pu,measure_mono_null (fun x hx => sub hx.1 hx.2) (measure_union_null an dn)⟩
  choose U op mem nu using one
  rcases ((singularSet q)ᶜ : Set X).eq_empty_or_nonempty with e|ne
  · apply measure_mono_null _ null
    intro x _
    by_contra h
    exact (Set.notMem_empty x) (e ▸ (show x ∈ (singularSet q)ᶜ from h))
  let : Nonempty ↥((singularSet q)ᶜ : Set X) := ne.to_subtype
  obtain ⟨i,cov⟩ := (HereditarilyLindelofSpace.isLindelof (singularSet q)ᶜ).indexed_countable_subcover
    U op (fun x m => mem_iUnion.mpr ⟨⟨x,m⟩,mem _⟩)
  apply measure_mono_null _ (measure_union_null null (measure_iUnion_null (fun n => nu (i n))))
  intro x xb
  by_cases xs : x ∈ singularSet q
  · exact Or.inl xs
  obtain ⟨n,hx⟩ := mem_iUnion.mp (cov xs)
  exact Or.inr (mem_iUnion.mpr ⟨n,hx,xb⟩)

theorem cutSet_null : C.sourceArea (cutSet q) = 0 := by
  apply aligned_null C a
  intro D f op _ nf z hz
  exact (cut_level (coefficient_nonzero_of_area a) op (show NaturalDevelopment q D f from nf) hz).mono
    fun _ h m => Or.inr (h m)

theorem cut_frontier_null (x : X) :
    C.sourceArea (frontier (connectedComponentIn (cutSet q)ᶜ x)) = 0 :=
  measure_mono_null (cut_frontier (coefficient_nonzero_of_area a) x).2.2.1 (cutSet_null C a)

theorem ReturnBox.frontier_null (R : ReturnBox q J) : C.sourceArea (frontier R.region) = 0 :=
  aligned_null C a R.aligned

end Teichmuller.Hubbard
