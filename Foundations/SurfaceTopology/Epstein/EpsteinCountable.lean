/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Foundations.SurfaceTopology.Epstein.EpsteinCut
/-!
# Countability after capping and lifting

A closed quotient with compact fibers descends a countable basis. A path connected
cover receives a continuous surjection from the space of based paths downstairs,
which permits a countable choice of local sheets covering the total space.
-/
@[expose] public section
open TopologicalSpace Set Function Topology
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

theorem closed_quotient_secondCountable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] {f : X → Y} (cont : Continuous f) (cl : IsClosedMap f)
    (sur : Surjective f) (cpt : ∀ x, IsCompact (f ⁻¹' {f x})) :
    SecondCountableTopology Y := by
  let B := countableBasis X
  let F := {t : Set (Set X) | t.Finite ∧ t ⊆ B}
  let G := fun t : Set (Set X) => (f '' (⋃₀ t)ᶜ)ᶜ
  have cF : F.Countable := countable_ofPred_finite_subset (countable_countableBasis X)
  refine IsTopologicalBasis.secondCountableTopology ?_ (cF.image G)
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨t,ht,rfl⟩
    have ho : IsOpen (⋃₀ t) := isOpen_sUnion (fun _ h => isOpen_of_mem_countableBasis (ht.2 h))
    exact (cl _ ho.isClosed_compl).isOpen_compl
  intro y U hy hu
  obtain ⟨x,rfl⟩ := sur y
  let b := {v ∈ B | v ⊆ f ⁻¹' U}
  have cov : f ⁻¹' {f x} ⊆ ⋃ v ∈ b, v := by
    intro z hz
    have hz' : z ∈ f ⁻¹' U := by rw [mem_preimage,show f z = f x from hz]; exact hy
    obtain ⟨v,hv,hzv,vu⟩ :=
      (isBasis_countableBasis X).exists_subset_of_mem_open hz' (hu.preimage cont)
    exact mem_iUnion₂.mpr ⟨v,⟨hv,vu⟩,hzv⟩
  obtain ⟨t,tb,ft,tc⟩ := (cpt x).elim_finite_subcover_image (c := id) (b := b)
    (fun _ h => isOpen_of_mem_countableBasis h.1) cov
  refine ⟨G t, ⟨t,⟨ft,fun _ h => (tb h).1⟩,rfl⟩,?_,?_⟩
  · rintro ⟨z,hz,he⟩
    obtain ⟨v,hv,hzv⟩ := mem_iUnion₂.mp (tc he)
    exact hz (mem_sUnion.mpr ⟨v,hv,hzv⟩)
  · intro z hz
    obtain ⟨w,rfl⟩ := sur z
    have hw : w ∈ ⋃₀ t := by
      by_contra h
      exact hz ⟨w,h,rfl⟩
    obtain ⟨v,hv,hvw⟩ := mem_sUnion.mp hw
    exact (tb hv).2 hvw

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]

theorem Cut.caps_secondCountable (D : Cut S) : SecondCountableTopology D.caps.Space :=
  closed_quotient_secondCountable continuous_quotient_mk' D.caps.closed
    (fun y => Quotient.exists_rep y) D.caps.fiber

theorem Cut.component_secondCountable (D : Cut S) (x : D.caps.Space) :
    SecondCountableTopology (pathComponent x) := by
  have := D.caps_secondCountable
  infer_instance

theorem cover_secondCountable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SecondCountableTopology X] [PathConnectedSpace E] {p : E → X} (cov : IsCoveringMap p) :
    SecondCountableTopology E := by
  let e := Classical.arbitrary E
  let A := ↥{a : C(I,X) | a 0 = p e}
  let H : C(I × A, X) := ⟨fun t => t.2.val t.1,
    (continuous_subtypeVal.comp continuous_snd).eval continuous_fst⟩
  let f := ContinuousMap.const A e
  have h0 : ∀ a, H (0,a) = p (f a) := fun a => a.property
  let h := cov.liftHomotopy H f h0
  let q : A → E := fun a => h (1,a)
  have cq : Continuous q := h.continuous.comp (continuous_const.prodMk continuous_id)
  have sq : Surjective q := by
    intro z
    let g := PathConnectedSpace.somePath e z
    let a : A := ⟨⟨p ∘ g, cov.continuous.comp g.continuous⟩,congrArg p g.source⟩
    have eq : (fun t => h (t,a)) = g := by
      refine cov.eq_of_comp_eq (h.continuous.comp (continuous_id.prodMk continuous_const))
        g.continuous ?_ 0 ((cov.liftHomotopy_zero H f h0 a).trans g.source.symm)
      exact funext fun t => congrFun (cov.liftHomotopy_lifts H f h0) (t,a)
    exact ⟨a,(congrFun eq 1).trans g.target⟩
  choose U hU _ using cov.isLocalHomeomorph
  obtain ⟨T,hT,ht⟩ := isOpen_iUnion_countable (fun x => q ⁻¹' (U x).source)
    (fun x => (U x).open_source.preimage cq)
  let : Countable T := hT.to_subtype
  have : ∀ i : T, SecondCountableTopology (U i.val).source :=
    fun i => (U i.val).toHomeomorphSourceTarget.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (fun i : T => (U i.val).open_source)
  apply eq_univ_of_forall
  intro z
  obtain ⟨a,rfl⟩ := sq z
  have ha : a ∈ ⋃ i ∈ T, q ⁻¹' (U i).source := by
    rw [ht]
    exact mem_iUnion.mpr ⟨q a,hU _⟩
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp ha
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩

end Surface.Epstein
end
open Surface.Epstein
#print axioms Cut.caps_secondCountable
#print axioms Cut.component_secondCountable
#print axioms cover_secondCountable
