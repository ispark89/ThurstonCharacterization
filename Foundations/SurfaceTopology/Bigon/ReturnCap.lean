/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.ReturnLog
public import Foundations.SurfaceTopology.Separation.SphereCut

@[expose] public section
open Surface.Separation Surface.Curves
/-! # The disk cut off by a returning arc -/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Bigon
open Pants
variable {D P U V : Set Y} {p : Y} {α : I → Y}

theorem _root_.Surface.Separation.SphereCut.swap {A : Set Y} (c : SphereCut D p A U V) :
    SphereCut D p A V U :=
  ⟨c.open_right,c.open_left,c.connected_right,c.connected_left,c.disjoint.symm,
    (union_comm _ _).trans c.cover,c.circle_right,c.circle_left,
    (inter_comm _ _).trans c.seam,(union_comm _ _).trans c.edges⟩

/-- A return on the same lifted line cuts off a Jordan domain with no
marked points even in its closure. Other excursions can still run inside it. -/
theorem unmarked_return_cap {T : Type} [TopologicalSpace T] [SimplyConnectedSpace T]
    [LocallyPathConnectedSpace T] {π' : T → Y} (cπ : Continuous π')
    (avoid : ∀ x, π' x ∉ P) (hd : Nonempty (D ≃ₜ Circle)) (av : Disjoint D P)
    (hp : p ∈ Dᶜ) (ca : Continuous α) (ia : Injective α) (a0 : α 0 ∈ D) (a1 : α 1 ∈ D)
    (inside : ∀ t : I, t ≠ 0 → t ≠ 1 → α t ∈ side D p)
    {β : I → T} (cb : Continuous β) (proj : ∀ t, π' (β t) = α t)
    {H : Set T} (conn : IsPreconnected H) (ha : β 0 ∈ H) (hb : β 1 ∈ H)
    (sub : π' '' H ⊆ D) :
    ∃ U V, SphereCut D p (range α) U V ∧ Disjoint (closure U) P := by
  obtain ⟨U,V,c⟩ := sphere_crosscut hd hp ca ia a0 a1 (fun t l r =>
    inside t (fun h => l.ne (congrArg Subtype.val h.symm)) (fun h => r.ne (congrArg Subtype.val h)))
  have clear {U V} (d : SphereCut D p (range α) U V) (dis : Disjoint U P) :
      Disjoint (closure U) P := by
    refine disjoint_left.mpr fun z hz h => ?_
    have m : z ∈ frontier U := ⟨hz,fun h' => disjoint_left.mp dis (interior_subset h') h⟩
    have j : z ∈ D ∪ range α := d.edges ▸ Or.inl m
    rcases j with i|⟨t,rfl⟩
    · exact disjoint_left.mp av i h
    · exact avoid (β t) ((proj t).symm ▸ h)
  by_cases l : Disjoint U P
  · exact ⟨U,V,c,clear c l⟩
  obtain ⟨x,xu,xp⟩ := not_disjoint_iff.mp l
  refine ⟨V,U,c.swap,clear c.swap (disjoint_left.mpr ?_)⟩
  intro y yv yp
  have xs : x ∈ side D p := ((show x ∈ side D p \ range α by rw [← c.cover]; exact Or.inl xu)).1
  have ys : y ∈ side D p := ((show y ∈ side D p \ range α by rw [← c.cover]; exact Or.inr yv)).1
  have m : y ∈ side (frontier U) x := by
    apply returning_arc_same_side cπ (fun z h => avoid z (h.symm ▸ xp))
      (fun z h => avoid z (h.symm ▸ yp)) hd (side_sub _ _ xs)
      (by rw [← show side D p = side D x from connectedComponentIn_eq xs]; exact ys)
      ca ia _ cb proj conn ha hb sub c.circle_left
    · rw [← c.edges]; exact subset_union_left
    · intro t ht
      by_contra! bad
      exact side_sub _ _ (inside t bad.1 bad.2) ht
  have sub' : side (frontier U) x ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases h : z ∈ closure U
    · exact Or.inl (by by_contra ne; exact side_sub _ _ hz ⟨h,fun i => ne (interior_subset i)⟩)
    · exact Or.inr h
  have a : x ∈ (frontier U)ᶜ := fun h => h.2 (c.open_left.interior_eq.symm ▸ xu)
  have inc := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    c.open_left isClosed_closure.isOpen_compl
    (disjoint_left.mpr (fun z hz h => h (subset_closure hz))) sub'
    ⟨x,mem_connectedComponentIn a,xu⟩
  exact disjoint_left.mp c.disjoint (inc m) yv

end Surface.Bigon
end
