/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinOrientGlue

/-! # Side labels associated to a straightening chart -/

@[expose] public section
open Set Function Topology Surface Thurston Filter
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] {C U A B : Set S}

theorem goodside_of_chart (c : OpenPartialHomeomorph S ℂ) (o : IsOpen U)
    (s : U ⊆ c.source) (h : ∀ x ∈ U, x ∈ C ↔ (c x).im = 0) :
    GoodSide C U {y | y ∈ U ∧ 0 < (c y).im} {y | y ∈ U ∧ (c y).im < 0} := by
  let P := {y | y ∈ U ∧ 0 < (c y).im}
  let N := {y | y ∈ U ∧ (c y).im < 0}
  have pos : IsOpen P := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have im := Complex.continuous_im.continuousAt.comp (c.continuousAt (s hx.1))
    exact inter_mem (o.mem_nhds hx.1) (im.preimage_mem_nhds (Ioi_mem_nhds hx.2))
  have neg : IsOpen N := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have im := Complex.continuous_im.continuousAt.comp (c.continuousAt (s hx.1))
    exact inter_mem (o.mem_nhds hx.1) (im.preimage_mem_nhds (Iio_mem_nhds hx.2))
  have dis : Disjoint P N := disjoint_left.mpr fun _ p n => p.2.not_gt n.2
  have cov : P ∪ N = U \ C := by
    ext x
    constructor
    · rintro (l|l)
      · exact ⟨l.1,fun k => l.2.ne' ((h x l.1).mp k)⟩
      exact ⟨l.1,fun k => l.2.ne ((h x l.1).mp k)⟩
    · rintro ⟨u,v⟩
      rcases lt_or_gt_of_ne (mt (h x u).mpr v) with l|l
      · exact Or.inr ⟨u,l⟩
      exact Or.inl ⟨u,l⟩
  have contact {x : S} (hx : x ∈ C ∩ U) :
      x ∈ closure P ∧ x ∈ closure N := by
    have src := s hx.2
    have im := (h x hx.2).mp hx.1
    let γ (t : ℝ) := c x + t * Complex.I
    have cg : Continuous γ := by unfold γ; fun_prop
    have base : γ 0 = c x := by simp [γ]
    have sample {V : Set S} (v : IsOpen V) (m : x ∈ V) :
        (V ∩ P).Nonempty ∧ (V ∩ N).Nonempty := by
      have nb := inter_mem (c.open_target.mem_nhds (c.map_source src))
        ((c.continuousAt_symm (c.map_source src)).preimage_mem_nhds
          (t:=V ∩ U) (by rw [c.left_inv src]; exact inter_mem (v.mem_nhds m) (o.mem_nhds hx.2)))
      obtain ⟨a,b,⟨l,r⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        (cg.continuousAt.preimage_mem_nhds (x:=0) (by rw [base]; exact nb))
      obtain ⟨p,hp,pr⟩ := exists_between r
      obtain ⟨q,aq,hq⟩ := exists_between l
      obtain ⟨pt,pv,pu⟩ := sub (show p ∈ Ioo a b from ⟨l.trans hp,pr⟩)
      obtain ⟨qt,qv,qu⟩ := sub (show q ∈ Ioo a b from ⟨aq,hq.trans r⟩)
      refine ⟨⟨c.symm (γ p),pv,pu,?_⟩,⟨c.symm (γ q),qv,qu,?_⟩⟩
      · rw [c.right_inv pt]
        simpa [γ,im] using hp
      · rw [c.right_inv qt]
        simpa [γ,im] using hq
    exact ⟨mem_closure_iff.mpr fun _ v m => (sample v m).1,
      mem_closure_iff.mpr fun _ v m => (sample v m).2⟩
  exact ⟨o,pos,neg,dis,cov,
    fun _ hx => ⟨(contact hx).1,fun p => (cov.subset (Or.inl (interior_subset p))).2 hx.1⟩,
    fun _ hx => ⟨(contact hx).2,fun p => (cov.subset (Or.inr (interior_subset p))).2 hx.1⟩⟩

theorem GoodSide.label (h : GoodSide C U A B) :
    Label C U (A.indicator (fun _ => (1 : ZMod 2))) := by
  refine ⟨?_,?_⟩
  · intro z m n
    rcases h.cover.symm.subset ⟨m,n⟩ with a|b
    · filter_upwards [h.oa.mem_nhds a] with t p
      rw [indicator_of_mem p,indicator_of_mem a]
    filter_upwards [h.ob.mem_nhds b] with t p
    rw [indicator_of_notMem (disjoint_right.mp h.dis p),
      indicator_of_notMem (disjoint_right.mp h.dis b)]
  · intro z m n V v i
    obtain ⟨W,sub,o,u⟩ := mem_nhds_iff.mp v
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl
    · obtain ⟨t,k,p⟩ := mem_closure_iff.mp (frontier_subset_closure (h.fb ⟨n,m⟩)) W o u
      exact ⟨t,sub k,(h.cover.subset (Or.inr p)).2,indicator_of_notMem (disjoint_right.mp h.dis p) _⟩
    obtain ⟨t,k,p⟩ := mem_closure_iff.mp (frontier_subset_closure (h.fa ⟨n,m⟩)) W o u
    exact ⟨t,sub k,(h.cover.subset (Or.inl p)).2,indicator_of_mem p _⟩

end Surface.Epstein
end
#print axioms Surface.Epstein.goodside_of_chart
#print axioms Surface.Epstein.GoodSide.label
