/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinWall

/-! # Local two-sidedness implies separation on a simply connected surface -/
@[expose] public section
open Set Function Topology Filter Surface Thurston
noncomputable section
namespace Surface.Curves
end Surface.Curves
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] {C V : Set S}

structure Label (C V : Set S) (f : S → ZMod 2) : Prop where
  const : ∀ z ∈ V, z ∉ C → ∀ᶠ t in 𝓝 z, f t = f z
  changes : ∀ z ∈ V, z ∈ C → ∀ U ∈ 𝓝 z, ∀ a, ∃ t ∈ U, t ∉ C ∧ f t = a

theorem phase_at (l : LocalSides C) (cl : IsClosed C) (x : S) :
    ∃ (V : Set S) (f : S → ZMod 2), IsOpen V ∧ x ∈ V ∧ Label C V f := by
  classical
  by_cases h : x ∈ C
  · obtain ⟨W,A,B,o,m,_,a,b,_,_,d,p,fa,fb⟩ := l h univ_mem
    let f (t : S) : ZMod 2 := if t ∈ A then 0 else 1
    refine ⟨W,f,o,m,?_,?_⟩
    · intro z w n
      rcases p.symm.subset ⟨w,n⟩ with u|u
      · filter_upwards [a.mem_nhds u] with t ht
        simp [f,u,ht]
      · filter_upwards [b.mem_nhds u] with t ht
        simp [f,disjoint_right.mp d u,disjoint_right.mp d ht]
    · intro z w n U hu i
      obtain ⟨O,s,r,k⟩ := mem_nhds_iff.mp hu
      rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl
      · obtain ⟨t,j,e⟩ := mem_closure_iff.mp
          (frontier_subset_closure (fa.symm.subset ⟨w,n⟩).2) _ r k
        exact ⟨t,s j,(p.subset (Or.inl e)).2,ite_eq_left e⟩
      · obtain ⟨t,j,e⟩ := mem_closure_iff.mp
          (frontier_subset_closure (fb.symm.subset ⟨w,n⟩).2) _ r k
        exact ⟨t,s j,(p.subset (Or.inr e)).2,ite_eq_right (disjoint_right.mp d e)⟩
  exact ⟨Cᶜ,fun _ => 0,cl.isOpen_compl,h,fun _ _ _ => Eventually.of_forall fun _ => rfl,
    fun _ m k => (m k).elim⟩

private theorem const_label {A : Set S} (c : IsPreconnected A) {f : S → ZMod 2}
    (loc : ∀ z ∈ A, ∀ᶠ t in 𝓝 z, f t = f z) {x y : S} (hx : x ∈ A) (hy : y ∈ A) :
    f x = f y :=
  c.induction₂ (fun u v => f u = f v)
    (fun _ hz => ((loc _ hz).mono fun _ e => e.symm).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx hy

private theorem Label.twovalues {f : S → ZMod 2} (h : Label C V f) {W A B : Set S}
    {z : S} (n : z ∈ C) (w : W ∈ 𝓝 z) (sub : W ⊆ V)
    (p : A ∪ B = W \ C) (a : IsConnected A) (b : IsConnected B) :
    ∃ i j : ZMod 2, i ≠ j ∧ (∀ t ∈ A, f t = i) ∧ (∀ t ∈ B, f t = j) := by
  obtain ⟨x,hx⟩ := a.nonempty
  obtain ⟨y,hy⟩ := b.nonempty
  have k {t} (m : t ∈ A ∪ B) := h.const _ (sub (p.subset m).1) (p.subset m).2
  have ka (t) (m : t ∈ A) : f t = f x :=
    const_label a.isPreconnected (fun _ r => k (Or.inl r)) m hx
  have kb (t) (m : t ∈ B) : f t = f y :=
    const_label b.isPreconnected (fun _ r => k (Or.inr r)) m hy
  refine ⟨_,_,?_,ka,kb⟩
  intro e
  obtain ⟨t,m,l,r⟩ := h.changes _ (sub (mem_of_mem_nhds w)) n _ w (f x + 1)
  have eq : f t = f x := (p.symm.subset ⟨m,l⟩).elim (ka t) (fun u => (kb t u).trans e.symm)
  exact one_ne_zero (add_left_cancel (r.symm.trans (eq.trans (add_zero _).symm)))

theorem Label.diff {Y : Set S} {f g : S → ZMod 2}
    (h : Label C V f) (k : Label C Y g) (l : LocalSides C)
    {z : S} (v : V ∈ 𝓝 z) (y : Y ∈ 𝓝 z) :
    ∃ a, ∀ᶠ t in 𝓝 z, t ∉ C → f t - g t = a := by
  by_cases n : z ∈ C
  · obtain ⟨W,A,B,o,m,s,_,_,a,b,_,p,_,_⟩ := l n (inter_mem v y)
    obtain ⟨i,j,e,fa,fb⟩ := h.twovalues n (o.mem_nhds m) (s.trans inter_subset_left) p a b
    obtain ⟨u,r,q,ga,gb⟩ := k.twovalues n (o.mem_nhds m) (s.trans inter_subset_right) p a b
    have same : ∀ i j u r : ZMod 2, i ≠ j → u ≠ r → j - r = i - u := by decide
    refine ⟨i-u,?_⟩
    filter_upwards [o.mem_nhds m] with t ht
    intro nt
    rcases p.symm.subset ⟨ht,nt⟩ with hA|hB
    · rw [fa t hA,ga t hA]
    · rw [fb t hB,gb t hB,same _ _ _ _ e q]
  refine ⟨f z - g z,?_⟩
  filter_upwards [h.const z (mem_of_mem_nhds v) n,k.const z (mem_of_mem_nhds y) n] with t a b
  exact fun _ => by rw [a,b]

theorem jordan_separates [SimplyConnectedSpace S] [T2Space S] [ChartedSpace Plane S]
    {C : Set S} (h : Jordan C) (l : LocalSides C) : ¬ IsPreconnected Cᶜ := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace Plane S
  have cl := (isCompact_iff_compactSpace.mpr h.some.symm.compactSpace).isClosed
  choose V f o m L using phase_at l cl
  have den : Dense Cᶜ := by
    intro z
    by_cases n : z ∈ C
    · apply mem_closure_iff.mpr
      intro W op k
      obtain ⟨t,ht,r,_⟩ := (L z).changes z (m z) n W (op.mem_nhds k) 0
      exact ⟨t,ht,r⟩
    exact subset_closure n
  obtain ⟨F,c,k⟩ := glue_phases cl den V o m f (fun x => (L x).const)
    (fun x y z a b => (L x).diff (L y) l ((o _).mem_nhds a) ((o _).mem_nhds b))
  intro conn
  let z := h.some.symm 1
  obtain ⟨a,u⟩ := k z.val z.val (m _)
  obtain ⟨W,s,p,w⟩ := eventually_nhds_iff.mp u
  obtain ⟨i,mi,ni,ei⟩ := (L z.val).changes _ (m _) z.property W (p.mem_nhds w) 0
  obtain ⟨j,mj,nj,ej⟩ := (L z.val).changes _ (m _) z.property W (p.mem_nhds w) 1
  have e := (s i mi ni).trans (s j mj nj).symm
  rw [ei,ej,const_label conn c ni nj] at e
  exact zero_ne_one (sub_left_inj.mp e)

end Surface.Epstein
end
