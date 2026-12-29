/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinFinite
public import Foundations.SurfaceTopology.Epstein.EpsteinSubdivision
/-! # Cutting a Jordan region into finitely many pieces

Cover the part away from the overlap of the two open sets by finitely many
neighborhoods. Each meets the original region in a preconnected set missing
the cutting curve. A cut separating two such witnesses leaves strictly fewer
witnesses on each side, irrespective of the number of boundary intersections.
-/

@[expose] public section
open Set Function Topology Surface Thurston
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]

theorem reduce_charts
    (cut : ∀ {U D A B : Set S}, Region U → RegularOn (closure U) →
      Split D A B → Jordan D → (D \ U).Nontrivial →
      ∀ {x y : S}, x ∈ U ∩ A → y ∈ U ∩ B →
        ∃ T V W, Chord U T V W ∧ T ⊆ D ∧
          ((x ∈ V ∧ y ∈ W) ∨ (x ∈ W ∧ y ∈ V))) : ReduceCharts S := by
  classical
  intro U D P Q r h k d j two op oq dp uq base
  let ι := {N : Set S // N ⊆ (frontier D)ᶜ ∧ IsPreconnected (N ∩ U)}
  let N (i : ι) := i.val
  have cover : closure U \ (P ∩ Q) ⊆ ⋃ i, interior (N i) := by
    rintro x ⟨xu,xn⟩
    have off : x ∈ (frontier D)ᶜ :=
      fun z => xn ⟨dp (frontier_subset_closure z),uq ⟨xu,fun y => d.off y z⟩⟩
    obtain ⟨M,n,s,c⟩ := r.small xu (isClosed_frontier.isOpen_compl.mem_nhds off)
    exact mem_iUnion.mpr ⟨⟨M,s,c⟩,mem_interior_iff_mem_nhds.mpr n⟩
  obtain ⟨t,ht⟩ := (k.diff (op.inter oq)).elim_finite_subcover
    (fun i => interior (N i)) (fun _ => isOpen_interior) cover
  suffices recurs : ∀ (s : Finset ι) {W : Set S}, Region W → W ⊆ U →
      (∀ i ∈ s, N i ∩ U ⊆ W) →
      closure W \ (P ∩ Q) ⊆ ⋃ i ∈ s, interior (N i) → IsDiskRegion W from
    recurs t r Subset.rfl (fun _ _ => inter_subset_right) ht
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro W w wu active cov
    by_cases l : closure W ⊆ P
    · exact base w wu (.inl l)
    by_cases m : closure W ⊆ Q
    · exact base w wu (.inr m)
    obtain ⟨a,aw,na⟩ := not_subset.mp m
    obtain ⟨b,bw,nb⟩ := not_subset.mp l
    have ad : a ∈ D := by
      by_contra n
      exact na (uq ⟨closure_mono wu aw,n⟩)
    have bd : b ∈ (closure D)ᶜ := fun z => nb (dp z)
    obtain ⟨i,hi,ai⟩ := mem_iUnion₂.mp (cov ⟨aw,fun p => na p.2⟩)
    obtain ⟨j',hj,bj⟩ := mem_iUnion₂.mp (cov ⟨bw,fun p => nb p.1⟩)
    obtain ⟨x,⟨xi,xd⟩,xw⟩ := touches aw (isOpen_interior.inter d.oa) ⟨ai,ad⟩
    obtain ⟨y,⟨yj,yd⟩,yw⟩ := touches bw (isOpen_interior.inter d.ob) ⟨bj,bd⟩
    obtain ⟨T,L,R,c,td,sep⟩ := cut w (h.mono (closure_mono wu)) d j
      (two.mono (fun _ z => ⟨z.1,fun e => z.2 (wu e)⟩)) ⟨xw,xd⟩ ⟨yw,yd⟩
    have child {A B : Set S} (a : Region A) (b : IsOpen B) (dis : Disjoint A B)
        (parts : A ∪ B = W \ T) (hit : x ∈ B ∨ y ∈ B) : IsDiskRegion A := by
      have sub : A ⊆ W := subset_union_left.trans (parts.subset.trans sdiff_subset)
      let keep (n : ι) := N n ∩ U ⊆ A
      have smaller : s.filter keep ⊂ s := by
        apply Finset.filter_ssubset.mpr
        rcases hit with hx|hy
        · exact ⟨i,hi,fun z => disjoint_left.mp dis (z ⟨interior_subset xi,wu xw⟩) hx⟩
        · exact ⟨j',hj,fun z => disjoint_left.mp dis (z ⟨interior_subset yj,wu yw⟩) hy⟩
      apply ih _ smaller a (sub.trans wu) (fun n hn => (Finset.mem_filter.mp hn).2)
      rintro z ⟨za,zn⟩
      obtain ⟨n,ns,nz⟩ := mem_iUnion₂.mp (cov ⟨closure_mono sub za,zn⟩)
      have both : N n ∩ U ⊆ A ∪ B := by
        rw [parts]
        exact fun _ p => ⟨active n ns p,fun e => n.property.1 p.1 (td e)⟩
      obtain ⟨p,pn,pa⟩ := touches za isOpen_interior nz
      have kn : keep n := n.property.2.subset_left_of_subset_union a.op b dis both
        ⟨p,⟨interior_subset pn,wu (sub pa)⟩,pa⟩
      exact mem_iUnion₂.mpr ⟨n,Finset.mem_filter.mpr ⟨ns,kn⟩,nz⟩
    exact c.glue (child c.left c.right.op c.dis c.cover
      (sep.elim (fun z => .inr z.2) (fun z => .inl z.1)))
      (child c.right c.left.op c.dis.symm ((union_comm _ _).trans c.cover)
        (sep.elim (fun z => .inl z.1) (fun z => .inr z.2)))

end Surface.Epstein
end

