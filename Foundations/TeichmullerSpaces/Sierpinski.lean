/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Geometry
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section
/-! # Sierpiński's theorem for the interval

A countable partition of an interval into closed sets is trivial. The
Baire argument takes place on the closed set where no part is a neighborhood.
-/
open Set Filter Topology
namespace Surface.Motion

theorem single_part {ι : Type*} [Countable ι] (A : ι → Set unitInterval)
    (c : ∀ i, IsClosed (A i)) (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (all : ⋃ i, A i = univ) : ∃ i, A i = univ := by
  let : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  let M := (⋃ i, interior (A i))ᶜ
  have cover (x : unitInterval) : ∃ i, x ∈ A i := mem_iUnion.mp (all.symm ▸ mem_univ x)
  have uniq {x : unitInterval} {i j} (hi : x ∈ A i) (hj : x ∈ A j) : i = j := by
    by_contra ne
    exact disjoint_left.mp (dis i j ne) hi hj
  have localize {W : Set unitInterval} {i} (hw : IsPreconnected W)
      (hit : (W ∩ A i).Nonempty) (sub : W ∩ M ⊆ A i) : W ⊆ A i := by
    obtain ⟨x,hx,hi⟩ := hit
    intro y hy
    obtain ⟨j,hj⟩ := cover y
    by_cases e : i = j
    · exact e.symm ▸ hj
    have cov : W ⊆ (A j)ᶜ ∪ interior (A j) := by
      intro z hz
      by_cases hzj : z ∈ A j
      · have out : z ∉ M := fun hm => e (uniq (sub ⟨hz,hm⟩) hzj)
        obtain ⟨k,hk⟩ := mem_iUnion.mp (not_not.mp out : z ∈ ⋃ k, interior (A k))
        exact Or.inr ((uniq (interior_subset hk) hzj) ▸ hk)
      exact Or.inl hzj
    have sep : Disjoint (A j)ᶜ (interior (A j)) :=
      disjoint_left.mpr fun _ h h' => h (interior_subset h')
    have out := hw.subset_left_of_subset_union (c j).isOpen_compl isOpen_interior sep cov
      ⟨x,hx,fun hxj => e (uniq hi hxj)⟩
    exact (out hy hj).elim
  by_cases n : M.Nonempty
  · let : Nonempty M := n.to_subtype
    have closed : IsClosed M := (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl
    let : TopologicalSpace.IsCompletelyPseudoMetrizableSpace M := closed.isCompletelyPseudoMetrizableSpace
    let F (i : ι) := (Subtype.val : M → unitInterval) ⁻¹' A i
    have cF (i) : IsClosed (F i) := (c i).preimage continuous_subtypeVal
    have allF : ⋃ i, F i = univ := by simp only [F, ← preimage_iUnion, all, preimage_univ]
    obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed (X := M) cF allF
    obtain ⟨V,op,eq⟩ := isOpen_induced_iff.mp (show IsOpen (interior (F i)) from isOpen_interior)
    have vin : x.val ∈ V := show x ∈ Subtype.val ⁻¹' V by rwa [eq]
    let W := connectedComponentIn V x.val
    have w : W ∈ 𝓝 x.val := connectedComponentIn_mem_nhds (op.mem_nhds vin)
    have sub : W ∩ M ⊆ A i := by
      rintro y ⟨hy,hm⟩
      have e : (⟨y,hm⟩ : M) ∈ Subtype.val ⁻¹' V := connectedComponentIn_subset V _ hy
      rw [eq] at e
      exact (show (⟨y,hm⟩ : M) ∈ F i from interior_subset e)
    have key : W ⊆ A i := localize isPreconnected_connectedComponentIn
      ⟨x.val,mem_of_mem_nhds w,(show x ∈ F i from interior_subset hx)⟩ sub
    exact (x.property (mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr
      (mem_of_superset w key)⟩)).elim
  obtain ⟨i,hi⟩ := cover 0
  exact ⟨i,eq_univ_of_univ_subset (localize isPreconnected_univ ⟨0,mem_univ _,hi⟩
    fun x h => (n ⟨x,h.2⟩).elim)⟩

end Surface.Motion
