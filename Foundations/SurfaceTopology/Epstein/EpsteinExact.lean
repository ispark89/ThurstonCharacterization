/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinBridge
@[expose] public section
open Surface.Annulus
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]
open Thurston.Sphere Pants
namespace Cut
variable [ChartedSpace Plane S] (D : Cut S)

/-- A one-sided chart up to the cut edge, with the far end omitted. -/
structure EdgeChart (i : Bool) (G : Set S) where
  C : Set Y
  p : Y
  q : Y
  circ : Nonempty (C ≃ₜ Circle)
  hp : p ∈ Cᶜ
  hq : q ∈ Cᶜ
  v : Y → S
  w : S → Y
  cv : ContinuousOn v (sleeve C p q)
  iv : InjOn v (sleeve C p q)
  cw : ContinuousOn w (v '' sleeve C p q)
  inv : LeftInvOn w v (sleeve C p q)
  edge : v '' C = D.level (if i then 1 else 0)
  away : Disjoint G (v '' sleeve C p q)
  meet : (v '' sleeve C p q) ∩ range D.b ⊆ v '' C
  near : ∃ O : Set S, IsOpen O ∧ (∀ z, (D.edge i z).val ∈ O) ∧
    O \ range D.b ⊆ v '' sleeve C p q

theorem exact_of_chart {f g : ℝ → S} (core : D.level mid = range f)
    (essential : ¬ BoundsDisk (range g)) {i : Bool} (H : D.EdgeChart i (range g))
    (near : ∀ O : Set S, IsOpen O → (∀ z, (D.edge i z).val ∈ O) →
      ∃ (A : Set S) (e : Circle × I ≃ₜ A), annulusLevel e 0 = range g ∧
        annulusLevel e 1 ⊆ O ∧ Disjoint A (range D.b)) :
    ∃ (W : Set S) (e : Circle × I ≃ₜ W), annulusLevel e 0 = range g ∧
      annulusLevel e 1 = range f := by
  obtain ⟨O,op,nb,small⟩ := H.near
  obtain ⟨A,e,l,r,off⟩ := near O op nb
  let M : Cut S := ⟨⟨Subtype.val ∘ e,continuous_subtypeVal.comp e.continuous⟩,
    Subtype.val_injective.comp e.injective⟩
  have av : Disjoint (range M.b) (range D.b) :=
    off.mono_left (by rintro _ ⟨x,rfl⟩; exact (e x).property)
  let j (z : Circle) := M.b (z,1)
  have mem (z) : j z ∈ H.v '' sleeve H.C H.p H.q :=
    small ⟨r ⟨z,rfl⟩,disjoint_left.mp av (mem_range_self (z,1))⟩
  have val (z) : H.v (H.w (j z)) = j z := by
    obtain ⟨x,hx,eq⟩ := mem z
    rw [← eq,H.inv hx]
  let J := range (H.w ∘ j)
  have sub : J ⊆ sleeve H.C H.p H.q := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,hx,eq⟩ := mem z
    simp only [comp_apply,← eq,H.inv hx]; exact hx
  have cj : Continuous j := M.b.continuous.comp (continuous_id.prodMk continuous_const)
  have inj : Injective (H.w ∘ j) := by
    intro a b eq
    have same : (a,(1:I)) = (b,1) := M.inj ((val a).symm.trans ((congrArg H.v eq).trans (val b)))
    exact (Prod.mk.inj same).1
  have hj : Nonempty (J ≃ₜ Circle) :=
    ⟨((H.cw.comp_continuous cj mem).isClosedEmbedding inj).isEmbedding.toHomeomorph.symm⟩
  have image : H.v '' J = M.level 1 := by
    unfold J
    rw [← range_comp,show H.v ∘ H.w ∘ j = j from funext val]
    rfl
  have dis : Disjoint J H.C := by
    apply disjoint_left.mpr
    intro x hx hc
    have a : H.v x ∈ M.level 1 := image ▸ mem_image_of_mem H.v hx
    have b : H.v x ∈ D.level (if i then 1 else 0) := H.edge ▸ mem_image_of_mem H.v hc
    obtain ⟨z,hz⟩ := a
    obtain ⟨y,hy⟩ := b
    exact disjoint_left.mp av ⟨_,hz⟩ ⟨_,hy⟩
  have ess : ¬ BoundsDisk (H.v '' J) := by
    rw [image]
    obtain ⟨a,_,eq⟩ := surface_annulus_boundary_isotopic_general e isClosed_empty (disjoint_empty _)
    rw [l] at eq
    change a '' range g = M.level 1 at eq
    rintro ⟨k,ik,bd⟩
    apply essential
    refine ⟨⟨a.symm ∘ k,a.symm.continuous.comp k.continuous⟩,a.symm.injective.comp ik,?_⟩
    change (a.symm ∘ k) '' _ = _
    rw [image_comp,bd,← eq,← image_comp]
    simp
  obtain ⟨B,s,t,u⟩ := bridge_annulus H.cv H.iv H.circ hj H.hp H.hq sub dis ess
  exact M.complete B D core l i (image.symm.trans s.symm) (t.trans H.edge) av
    (H.away.mono_right u) (by rw [t]; exact fun _ x => H.meet ⟨u x.1,x.2⟩)
end Cut
end Surface.Epstein
end
#print axioms Surface.Epstein.Cut.exact_of_chart
