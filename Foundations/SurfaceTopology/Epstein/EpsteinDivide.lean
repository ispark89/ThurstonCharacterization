/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinSubdivision
@[expose] public section
open HyperbolicSurface.Representatives
open Set Function Topology Surface Thurston Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {A B C D U V W : Set S}

theorem Region.inside (r : Region U) (h : RegularOn (closure U))
    (c : Jordan C) (m : C ⊆ closure U) :
    ∃ V, Region V ∧ V ⊆ U ∧ frontier V = C := by
  obtain ⟨A,B,s,a,b⟩ := h c m
  have hand {X Y : Set S} (p : Split C X Y) (l : (closure U)ᶜ ⊆ Y) : X ⊆ U := by
    have sub : X ⊆ closure U := by
      intro x hx
      by_contra n
      exact disjoint_left.mp p.dis hx (l n)
    exact (p.oa.subset_interior_iff.mpr sub).trans r.reg.subset
  rcases choose_side r.extc.isPreconnected s.oa s.ob s.dis
      (by rw [s.cover]; exact compl_subset_compl.mpr m) with t|t
  · exact ⟨B,s.symm.region b a c,hand s.symm t,s.fb⟩
  · exact ⟨A,s.region a b c,hand s t,s.fa⟩

private theorem compare_regions (v : Region V) (w : Region W) (m : V ⊆ U)
    (eq : frontier V ∩ U = frontier W ∩ U) (p : (V ∩ W).Nonempty) : V ⊆ W := by
  apply v.con.isPreconnected.subset_left_of_subset_union w.op w.split.ob w.split.dis _ p
  rw [w.split.cover]
  exact fun x hx t => v.split.off hx (eq.symm.subset ⟨t,m hx⟩).1

variable [T2Space S] [ChartedSpace Plane S]

private theorem fill_sector (v : Region V) (w : Region W) (o : IsOpen U)
    (eq : frontier V ∩ U = frontier W ∩ U) (d : Disjoint V W)
    {x : S} (f : x ∈ frontier V) (u : x ∈ U) :
    x ∈ interior (closure V ∪ closure W) := by
  obtain ⟨O,E,F,op,k,sub,_,_,a,b,_,p,_,_⟩ := v.rim.sides f (o.mem_nhds u)
  have hit {Z : Set S} (r : Region Z) (g : frontier V ∩ U = frontier Z ∩ U) :
      E ⊆ Z ∨ F ⊆ Z := by
    have e : E ∪ F = O \ frontier Z := by
      rw [p]
      exact Set.ext fun y => ⟨fun i => ⟨i.1,fun l => i.2 (g.symm.subset ⟨l,sub i.1⟩).1⟩,
        fun i => ⟨i.1,fun l => i.2 (g.subset ⟨l,sub i.1⟩).1⟩⟩
    have n : E ∪ F ∈ 𝓝[(frontier Z)ᶜ] x := by
      rw [e,sdiff_eq,inter_comm]
      exact inter_mem_nhdsWithin _ (op.mem_nhds k)
    exact (r.split.match_sides a.isPreconnected b.isPreconnected
      (by rw [e]; exact fun _ h => h.2) (g.subset ⟨f,u⟩).1 n).imp And.left And.right
  have cover : E ∪ F ⊆ V ∪ W := by
    rcases hit v rfl with l|l <;> rcases hit w eq with m|m
    · obtain ⟨z,hz⟩ := a.nonempty
      exact (disjoint_left.mp d (l hz) (m hz)).elim
    · exact union_subset_union l m
    · exact (union_subset_union m l).trans (union_comm _ _).subset
    · obtain ⟨z,hz⟩ := b.nonempty
      exact (disjoint_left.mp d (l hz) (m hz)).elim
  rw [p] at cover
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (op.mem_nhds k) fun y hy => ?_)
  by_cases t : y ∈ frontier V
  · exact Or.inl (frontier_subset_closure t)
  exact union_subset_union subset_closure subset_closure (cover ⟨hy,t⟩)

private theorem fill_region (r : Region U) (v : Region V) (w : Region W)
    (l : V ⊆ U) (m : W ⊆ U) (eq : frontier V ∩ U = frontier W ∩ U)
    (d : Disjoint V W) : closure V ∪ closure W = closure U := by
  let K := closure V ∪ closure W
  have ck : IsClosed K := isClosed_closure.union isClosed_closure
  have n : V ⊆ interior K := v.op.subset_interior_iff.mpr (subset_closure.trans subset_union_left)
  apply Subset.antisymm (union_subset (closure_mono l) (closure_mono m))
  apply closure_minimal _ ck
  apply Subset.trans _ (interior_subset (s := K))
  obtain ⟨z,hz⟩ := v.con.nonempty
  refine r.con.isPreconnected.subset_left_of_subset_union isOpen_interior ck.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) ?_ ⟨z,l hz,n hz⟩
  intro x hx
  by_cases g : x ∈ K
  · left
    by_cases a : x ∈ V
    · exact n a
    by_cases b : x ∈ W
    · exact (w.op.subset_interior_iff.mpr
        (show W ⊆ K from subset_closure.trans subset_union_right)) b
    refine fill_sector v w r.op eq d ?_ hx
    rcases g with g|g
    · exact ⟨g,fun t => a (interior_subset t)⟩
    · exact (eq.symm.subset ⟨⟨g,fun t => b (interior_subset t)⟩,hx⟩).1
  exact Or.inr g

/-- When every Jordan curve separates, a crosscut of a Jordan region
splits it into two smaller Jordan regions. -/
theorem subdivision (r : Region U) (h : RegularOn (closure U))
    {a : I → S} (ca : Continuous a) (ia : Injective a) (a0 : a 0 ∈ frontier U)
    (a1 : a 1 ∈ frontier U) (ins : a '' Ioo (0:I) 1 ⊆ U) :
    ∃ V W, Chord U (a '' Ioo (0:I) 1) V W := by
  obtain ⟨C,E,c,e,both,un,diff⟩ := cut_pair r.rim ca ia a0 a1
    (fun t ht => r.split.off (ins ⟨t,ht,rfl⟩))
  have ends : range a ⊆ frontier U ∪ a '' Ioo (0:I) 1 := by
    rintro _ ⟨t,rfl⟩
    rcases eq_or_lt_of_le (show (0:I) ≤ t from t.property.1) with t0|lo
    · left; rwa [show t = 0 from t0.symm]
    rcases eq_or_lt_of_le (show t ≤ (1:I) from t.property.2) with t1|hi
    · left; rwa [show t = 1 from t1]
    exact Or.inr ⟨t,⟨lo,hi⟩,rfl⟩
  have cl : C ∪ E ⊆ closure U := un.subset.trans
    (union_subset frontier_subset_closure
      (ends.trans (union_subset frontier_subset_closure (ins.trans subset_closure))))
  obtain ⟨V,v,l,f⟩ := r.inside h c (subset_union_left.trans cl)
  obtain ⟨W,w,m,g⟩ := r.inside h e (subset_union_right.trans cl)
  have top : (C ∪ E) ∩ U ⊆ a '' Ioo (0:I) 1 := by
    intro x hx
    exact (ends ((un.subset hx.1).resolve_left (r.split.off hx.2))).resolve_left (r.split.off hx.2)
  have bot : a '' Ioo (0:I) 1 ⊆ (C ∩ E) ∩ U :=
    subset_inter ((image_subset_range _ _).trans both.symm.subset) ins
  have s : frontier V ∩ U = a '' Ioo (0:I) 1 := by
    rw [f]
    exact Subset.antisymm ((inter_subset_inter subset_union_left Subset.rfl).trans top)
      (bot.trans (inter_subset_inter inter_subset_left Subset.rfl))
  have t : frontier W ∩ U = a '' Ioo (0:I) 1 := by
    rw [g]
    exact Subset.antisymm ((inter_subset_inter subset_union_right Subset.rfl).trans top)
      (bot.trans (inter_subset_inter inter_subset_right Subset.rfl))
  have eq := s.trans t.symm
  have d : Disjoint V W := by
    refine disjoint_left.mpr fun x hx hy => diff ?_
    have e' := Subset.antisymm (compare_regions v w l eq ⟨x,hx,hy⟩)
      (compare_regions w v m eq.symm ⟨x,hy,hx⟩)
    rw [← f,← g,e']
  have fill := fill_region r v w l m eq d
  refine ⟨V,W,v,w,d,?_,s,?_⟩
  · apply Subset.antisymm
    · rintro x (a|a)
      · exact ⟨l a,fun i => v.split.off a (s.symm.subset i).1⟩
      · exact ⟨m a,fun i => w.split.off a (t.symm.subset i).1⟩
    intro x hx
    rcases fill.symm.subset (subset_closure hx.1) with j|j
    · exact Or.inl (Classical.byContradiction fun n => hx.2 (s.subset ⟨⟨j,fun b => n (interior_subset b)⟩,hx.1⟩))
    · exact Or.inr (Classical.byContradiction fun n => hx.2 (t.subset ⟨⟨j,fun b => n (interior_subset b)⟩,hx.1⟩))
  rintro ⟨p⟩ ⟨q⟩
  have meet : closure V ∩ closure W = frontier V ∩ frontier W := by
    refine Subset.antisymm ?_ (inter_subset_inter frontier_subset_closure frontier_subset_closure)
    rintro x ⟨j,k⟩
    constructor
    · refine ⟨j,fun b => ?_⟩
      obtain ⟨y,hy,gy⟩ := touches k v.op (interior_subset b)
      exact disjoint_left.mp d hy gy
    · refine ⟨k,fun b => ?_⟩
      obtain ⟨y,hy,gy⟩ := touches j w.op (interior_subset b)
      exact disjoint_left.mp d gy hy
  have seam : closure V ∩ closure W = range a := by rw [meet,f,g,both]
  unfold IsDiskRegion
  rw [← fill]
  apply glue_disks p q ca ia seam
  rw [meet,show frontier (closure V) = frontier V by
    rw [frontier,closure_closure,v.reg,v.op.frontier_eq],
    show frontier (closure W) = frontier W by
      rw [frontier,closure_closure,w.reg,w.op.frontier_eq]]

end Surface.Epstein
end

