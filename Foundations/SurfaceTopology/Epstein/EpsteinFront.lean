/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinWall

/-!
# Propagating a frontier along a Jordan curve
Each open part of a separation touches the entire curve. Three nonempty
parts would have to meet the same two local sectors at a boundary point.
-/
@[expose] public section
open Set Function Topology Filter Surface Thurston
noncomputable section
namespace Surface.Curves
end Surface.Curves
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [ConnectedSpace S] {C A B : Set S}

theorem front_propagates (l : LocalSides C) (hc : Jordan C) (a : IsOpen A) (b : IsOpen B)
    (d : Disjoint A B) (p : A ∪ B = Cᶜ) (n : A.Nonempty) : frontier A = C := by
  have sub : frontier A ⊆ C := by
    rintro z ⟨h,k⟩
    by_contra m
    have zb := (p.symm.subset m).resolve_left (fun e => k (a.interior_eq.symm.subset e))
    exact disjoint_left.mp (d.closure_left b) h zb
  have con : IsConnected C := by
    have k := isConnected_range (continuous_subtypeVal.comp hc.some.symm.continuous)
    rwa [range_comp,hc.some.symm.surjective.range_eq,image_univ,Subtype.range_val] at k
  obtain ⟨u,hu⟩ : (frontier A).Nonempty := by
    by_contra h
    have e := (isClopen_iff_frontier_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)).eq_univ n
    obtain ⟨v,w⟩ := con.nonempty
    exact p.subset (Or.inl (e.symm.subset (mem_univ v))) w
  have loc (x) (hx : x ∈ C) : ∀ᶠ y in 𝓝[C] x, x ∈ frontier A ↔ y ∈ frontier A := by
    by_cases m : x ∈ frontier A
    · obtain ⟨V,L,R,o,k,_,_,_,aL,aR,_,r,f,g⟩ := l hx univ_mem
      obtain ⟨z,w,h⟩ := mem_closure_iff.mp m.1 V o k
      have s : L ∪ R ⊆ A ∪ B := r.subset.trans ((sdiff_subset_compl V C).trans p.symm.subset)
      have h' : z ∈ L ∪ R := r.symm.subset ⟨w,p.subset (Or.inl h)⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (o.mem_nhds k)] with y yc yv
      refine ⟨fun _ => ⟨?_,fun e => p.subset (Or.inl (interior_subset e)) yc⟩,fun _ => m⟩
      rcases h' with i|i
      · have sl := aL.isPreconnected.subset_left_of_subset_union a b d
          (subset_union_left.trans s) ⟨z,i,h⟩
        exact closure_mono sl (frontier_subset_closure (f.symm.subset ⟨yv,yc⟩).2)
      · have sr := aR.isPreconnected.subset_left_of_subset_union a b d
          (subset_union_right.trans s) ⟨z,i,h⟩
        exact closure_mono sr (frontier_subset_closure (g.symm.subset ⟨yv,yc⟩).2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_frontier.isOpen_compl.mem_nhds m)]
      with y e
    exact iff_of_false m e
  refine Subset.antisymm sub ?_
  intro y hy
  exact (con.isPreconnected.induction₂ (fun x z => x ∈ frontier A ↔ z ∈ frontier A)
    loc (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (sub hu) hy).mp hu

theorem part_connected (l : LocalSides C) (hc : Jordan C) (s : Split C A B)
    (n : A.Nonempty) : IsConnected A := by
  refine ⟨n,?_⟩
  intro U V o q sub nu nv
  by_contra no
  let z := hc.some.symm 1
  have cut {P Q : Set S} (hp : IsOpen P) (hq : IsOpen Q) (part : A ⊆ P ∪ Q)
      (np : (A ∩ P).Nonempty) (off : ¬ (A ∩ (P ∩ Q)).Nonempty) :
      z.val ∈ closure (A ∩ P) := by
    have e : (A ∩ P) ∪ (A ∩ Q ∪ B) = Cᶜ := by
      rw [← union_assoc,← inter_union_distrib_left,inter_eq_left.mpr part,s.cover]
    have d : Disjoint (A ∩ P) (A ∩ Q ∪ B) := by
      refine disjoint_left.mpr ?_
      rintro x ⟨u,v⟩ (⟨_,w⟩|w)
      · exact off ⟨x,u,v,w⟩
      · exact disjoint_left.mp s.dis u w
    have f := front_propagates l hc (s.oa.inter hp) ((s.oa.inter hq).union s.ob) d e np
    exact frontier_subset_closure (f.symm.subset z.property)
  have u := cut o q sub nu no
  have v := cut q o (sub.trans (union_comm U V).subset) nv (by rwa [inter_comm V U])
  obtain ⟨W,L,R,w,m,_,_,_,a,b,_,p,_,_⟩ := l z.property univ_mem
  have cover : L ∪ R ⊆ A ∪ B := by
    rw [p,s.cover]; exact fun _ h => h.2
  obtain ⟨i,wi,ia,iu⟩ := mem_closure_iff.mp u W w m
  obtain ⟨j,wj,ja,jv⟩ := mem_closure_iff.mp v W w m
  have bz : z.val ∈ closure B := frontier_subset_closure (s.fb.symm.subset z.property)
  obtain ⟨k,wk,kb⟩ := mem_closure_iff.mp bz W w m
  have ik := p.symm.subset ⟨wi,s.cover.subset (Or.inl ia)⟩
  have jk := p.symm.subset ⟨wj,s.cover.subset (Or.inl ja)⟩
  have sep {X Y : Set S} (cx : IsConnected X) (cy : IsConnected Y)
      (h : X ∪ Y ⊆ A ∪ B) (r : k ∈ X) (t : i ∈ X ∪ Y) (u : j ∈ X ∪ Y) : False := by
    have xb := cx.isPreconnected.subset_right_of_subset_union s.oa s.ob s.dis
      (subset_union_left.trans h) ⟨k,r,kb⟩
    have yi := t.resolve_left (fun e => disjoint_left.mp s.dis ia (xb e))
    have yj := u.resolve_left (fun e => disjoint_left.mp s.dis ja (xb e))
    have ya := cy.isPreconnected.subset_left_of_subset_union s.oa s.ob s.dis
      (subset_union_right.trans h) ⟨i,yi,ia⟩
    obtain ⟨x,xy,hx⟩ := cy.isPreconnected U V o q (ya.trans sub) ⟨i,yi,iu⟩ ⟨j,yj,jv⟩
    exact no ⟨x,ya xy,hx⟩
  rcases p.symm.subset ⟨wk,s.cover.subset (Or.inr kb)⟩ with e|e
  · exact sep a b cover e ik jk
  · exact sep b a ((union_comm R L).subset.trans cover) e ik.symm jk.symm

theorem split_of_sep [T2Space S] [ChartedSpace Plane S] (l : LocalSides C) (hc : Jordan C)
    (sep : ¬ IsPreconnected Cᶜ) : ∃ A B, Split C A B ∧ IsConnected A ∧ IsConnected B := by
  have op := (isCompact_iff_compactSpace.mpr hc.some.symm.compactSpace).isClosed.isOpen_compl
  unfold IsPreconnected at sep
  simp only [not_forall] at sep
  obtain ⟨U,V,o,q,k,n,m,dis⟩ := sep
  have a := op.inter o
  have b := op.inter q
  have d : Disjoint (Cᶜ ∩ U) (Cᶜ ∩ V) :=
    disjoint_left.mpr fun x i j => dis ⟨x,i.1,i.2,j.2⟩
  have p : Cᶜ ∩ U ∪ Cᶜ ∩ V = Cᶜ := by rw [← inter_union_distrib_left,inter_eq_left.mpr k]
  have f := front_propagates l hc a b d p n
  have r := (union_comm _ _).trans p
  have g := front_propagates l hc b a d.symm r m
  have s : Split C _ _ := ⟨a,b,d,p,f,g⟩
  exact ⟨_,_,s,part_connected l hc s n,part_connected l hc ⟨b,a,d.symm,r,g,f⟩ m⟩

end Surface.Epstein
end
