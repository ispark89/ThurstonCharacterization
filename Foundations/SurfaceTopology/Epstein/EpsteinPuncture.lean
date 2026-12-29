/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinUniversal
public import Foundations.SurfaceTopology.Epstein.EpsteinBrown

@[expose] public section
/-! # Compact covering spaces in Epstein's disk argument

On a compact surface one can apply the increasing-union theorem to the
complement of a point and use uniqueness of the one-point compactification.
A connected cover of a simply connected base descends without any further
classification of deck transformations. -/
open Set Function Topology Surface
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]

theorem sphere_of_puncture [T2Space X] [CompactSpace X] (x : X) {j : ℂ → X}
    (hj : IsOpenEmbedding j) (hr : range j = {x}ᶜ) :
    Nonempty (X ≃ₜ OnePoint ℂ) :=
  ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq x j hj.isEmbedding hr).symm⟩

theorem sphere_of_puncture_homeomorph [T2Space X] [CompactSpace X] (x : X)
    (h : ↥({x}ᶜ : Set X) ≃ₜ ℂ) : Nonempty (X ≃ₜ OnePoint ℂ) := by
  have op : IsOpen ({x}ᶜ : Set X) := isOpen_compl_singleton
  apply sphere_of_puncture x (op.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding)
  rw [range_comp, h.symm.surjective.range_eq, image_univ, Subtype.range_val]

theorem compact_surface_second_countable (X : Type) [TopologicalSpace X]
    [CompactSpace X] [ChartedSpace Plane X] : SecondCountableTopology X := by
  let V : X → Set X := fun x => (chartAt Plane x).source
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V
    (fun x => (chartAt Plane x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source Plane x⟩)
  have : ∀ i : t, SecondCountableTopology (V i.val) :=
    fun i => (chartAt Plane i.val).toHomeomorphSourceTarget.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : t => V i.val) (fun i => (chartAt Plane i.val).open_source)
  apply eq_univ_of_forall
  intro y
  obtain ⟨i,h⟩ := mem_iUnion.mp (ht (mem_univ y))
  obtain ⟨hi,hy⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hy⟩

@[instance_reducible]
def open_surface [ChartedSpace Plane X] {U : Set X} (op : IsOpen U) :
    ChartedSpace Plane U where
  atlas := univ
  chartAt z := (op.isOpenEmbedding_subtypeVal.isLocalHomeomorph.localInverseAt z).symm.trans
    (chartAt Plane z.val)
  mem_chart_source z := by
    let l := op.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    refine ⟨l.self_mem_localInverseAt_target,?_⟩
    change (l.localInverseAt z).symm z ∈ (chartAt Plane z.val).source
    rw [IsLocalHomeomorph.localInverseAt_symm]
    exact mem_chart_source Plane _
  chart_mem_atlas _ := trivial

def EngulfsOff (x : X) : Prop :=
  ∀ K : Set X, IsCompact K → x ∉ K →
    ∃ f : ℂ → X, IsOpenEmbedding f ∧ K ⊆ range f ∧ x ∉ range f

theorem EngulfsOff.punctured [T1Space X] {x : X} (h : EngulfsOff x) :
    ∀ K : Set ↥({x}ᶜ : Set X), IsCompact K →
      ∃ f : ℂ → ↥({x}ᶜ : Set X), IsOpenEmbedding f ∧ K ⊆ range f := by
  intro K hK
  obtain ⟨f,ef,s,m⟩ := h _ (hK.image continuous_subtypeVal)
    (by rintro ⟨y,_,e⟩; exact y.property e)
  let j : ℂ → ↥({x}ᶜ : Set X) := fun z => ⟨f z,fun e => m ⟨z,e⟩⟩
  have op : IsOpen ({x}ᶜ : Set X) := isOpen_compl_singleton
  refine ⟨j, op.isOpenEmbedding_subtypeVal.of_comp j ef, ?_⟩
  intro y hy
  obtain ⟨z,hz⟩ := s (mem_image_of_mem Subtype.val hy)
  exact ⟨z,Subtype.ext hz⟩

theorem covering_homeomorph [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [ConnectedSpace E] {p : E → X} (cov : IsCoveringMap p) : Nonempty (X ≃ₜ E) := by
  let a := Classical.arbitrary E
  obtain ⟨g,⟨ha,hg⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) (p a) a rfl
  have l : p ∘ g = id := hg
  have r : g ∘ p = id := cov.eq_of_comp_eq (g.continuous.comp cov.continuous)
    continuous_id (by rw [← comp_assoc,l]; rfl) a ha
  exact ⟨{
    toFun := g
    invFun := p
    left_inv := fun z => congrFun l z
    right_inv := fun z => congrFun r z
    continuous_toFun := g.continuous
    continuous_invFun := cov.continuous }⟩

theorem model_of_spherical_cover [SimplyConnectedSpace X] [ChartedSpace Plane X]
    [ConnectedSpace E] {p : E → X} (cov : IsCoveringMap p)
    (s : Nonempty (E ≃ₜ OnePoint ℂ)) : Cut.PlaneOrSphere X := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace Plane X
  exact Or.inr ⟨(covering_homeomorph cov).some.trans s.some⟩

theorem model_of_planar_cover {p : E → X} (cov : IsCoveringMap p)
    (onto : Surjective p) (s : Nonempty (E ≃ₜ ℂ)) : Cut.PlaneOrSphere X :=
  Or.inl ⟨_,cov.comp_homeomorph s.some.symm,onto.comp s.some.symm.surjective⟩

section Brown

theorem sphere_of_engulfsOff [CompactSpace E] [T2Space E] [ChartedSpace Plane E]
    {x : E} (h : EngulfsOff x) : Nonempty (E ≃ₜ OnePoint ℂ) := by
  have : SecondCountableTopology E := compact_surface_second_countable E
  let U : Set E := {x}ᶜ
  let : ChartedSpace Plane U := open_surface isOpen_compl_singleton
  exact sphere_of_puncture_homeomorph x (Brown.plane h.punctured).some

theorem compact_cover_model [SimplyConnectedSpace X] [ChartedSpace Plane X]
    [ConnectedSpace E] [CompactSpace E] [T2Space E] [ChartedSpace Plane E]
    {p : E → X} (cov : IsCoveringMap p) {x : E} (h : EngulfsOff x) : Cut.PlaneOrSphere X :=
  model_of_spherical_cover cov (sphere_of_engulfsOff h)

end Brown

end Surface.Epstein
end
open Surface.Epstein
#print axioms sphere_of_puncture
#print axioms compact_cover_model
#print axioms model_of_planar_cover
