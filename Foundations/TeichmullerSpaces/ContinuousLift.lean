/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Sierpinski

@[expose] public section
/-! # Recognizing continuous lifts by comparison with paths -/
open Set Function Filter Topology
open scoped unitInterval
namespace Surface.Motion

/-- Over a locally path connected domain a lift to a countable covering is
continuous if its coincidences with continuous lifts along paths are closed.
Apply Sierpiński to the sheets above each path in a single trivialization. -/
theorem continuous_lift {E X B : Type*} [TopologicalSpace E] [LocallyPathConnectedSpace E]
    [TopologicalSpace X] [TopologicalSpace B] {p : X → B} (cov : IsCoveringMap p)
    {u : E → X} {t : E} (cnt : (p ⁻¹' {p (u t)}).Countable)
    {V : Set E} (hv : V ∈ 𝓝 t) (c : ∀ z ∈ V, ContinuousAt (p ∘ u) z)
    (test : ∀ q : I → E, Continuous q → (∀ s, q s ∈ V) →
      ∀ b : I → X, Continuous b → IsClosed {s | u (q s) = b s}) :
    ContinuousAt u t := by
  let J := ↥(p ⁻¹' {p (u t)})
  have : Countable J := countable_coe_iff.mpr cnt
  obtain ⟨_,U,hu,ho,_,H,he⟩ := cov (p (u t))
  let W := V ∩ (p ∘ u) ⁻¹' U
  have hw : W ∈ 𝓝 t := inter_mem hv ((c t (mem_of_mem_nhds hv)).preimage_mem_nhds (ho.mem_nhds hu))
  let i : J := (H ⟨u t,hu⟩).2
  let A := pathComponentIn W t
  have ha : A ∈ 𝓝 t := pathComponentIn_mem_nhds hw
  have sub : A ⊆ W := pathComponentIn_subset
  have cf : Continuous (fun x : A => p (u x.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (c x.val (sub x.property).1).comp continuous_subtypeVal.continuousAt
  let f : A → U := fun x => ⟨p (u x.val), (sub x.property).2⟩
  have hf : Continuous f := cf.subtype_mk _
  suffices e : A.domRestrict u = fun x => (H.symm (f x,i)).val by
    have cA : ContinuousOn u A := continuousOn_iff_continuous_domRestrict.mpr (by
      rw [e]
      exact continuous_subtypeVal.comp (H.symm.continuous.comp (hf.prodMk continuous_const)))
    exact cA.continuousAt ha
  funext x
  obtain ⟨q,hq⟩ := x.property
  let g (s : I) : p ⁻¹' U := ⟨u (q s),(hq s).2⟩
  have cg : Continuous (fun s => (H (g s)).1) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun s => (H (g s)).1.val)
    simp only [he]
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (c (q s) (hq s).1).comp q.continuous.continuousAt
  let D (j : J) := {s : I | (H (g s)).2 = j}
  have closed (j : J) : IsClosed (D j) := by
    convert test q q.continuous (fun s => (hq s).1) (fun s => (H.symm ((H (g s)).1,j)).val)
      (continuous_subtypeVal.comp (H.symm.continuous.comp (cg.prodMk continuous_const))) using 1
    ext s
    change (H (g s)).2 = j ↔ (g s).val = (H.symm ((H (g s)).1,j)).val
    rw [← Subtype.ext_iff,H.eq_symm_apply, Prod.ext_iff]
    simp
  have dis (j k : J) (ne : j ≠ k) : Disjoint (D j) (D k) :=
    Set.disjoint_left.mpr (fun _ h h' => ne (Eq.trans (Eq.symm h) h'))
  have covD : ⋃ j, D j = univ := eq_univ_of_forall (fun s => mem_iUnion.mpr ⟨_,rfl⟩)
  obtain ⟨j,hj⟩ := single_part D closed dis covD
  have eq (s : I) : (H (g s)).2 = j := show s ∈ D j from hj.symm ▸ mem_univ s
  have ij : i = j := by
    have e : g 0 = ⟨u t,hu⟩ := Subtype.ext (congrArg u q.source)
    simpa only [e] using eq 0
  have e : g 1 = ⟨u x.val,(sub x.property).2⟩ := Subtype.ext (congrArg u q.target)
  change u x.val = _
  rw [← q.target]
  apply congrArg Subtype.val (show g 1 = _ from ?_)
  apply H.eq_symm_apply.mpr
  refine Prod.ext (Subtype.ext ?_) ((eq 1).trans ij.symm)
  rw [he,e]

end Surface.Motion
