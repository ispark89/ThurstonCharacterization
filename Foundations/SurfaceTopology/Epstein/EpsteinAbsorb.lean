/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinEnd
public import Foundations.SurfaceTopology.Epstein.EpsteinSelect
public import Foundations.SurfaceTopology.Epstein.EpsteinCompactJordan

/-!
# Growing a Jordan domain

Cut its exterior along arcs on the rim of a second disk until the prescribed
compact subset of that disk has been absorbed. A fixed connected set
escaping every compact set determines which side of each cut to retain.
-/
@[expose] public section
open Set Function Topology Surface Thurston
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {A B C D U V W K : Set S}

variable [T2Space S] [ChartedSpace Plane S] [SimplyConnectedSpace S]

theorem Region.compact_across (r : Region U) (n : ¬ IsCompact (closure U)) :
    IsCompact (closure (closure U)ᶜ) := by
  obtain ⟨V,s,k,e⟩ := compact_jordan r.rim
  rcases s.only_sides r e with h|h
  · exact (n (h ▸ k)).elim
  · exact h ▸ k

private theorem absorb_aux (d : Round D) (r : Region U) (two : (frontier D \ U).Nontrivial)
    {Y : Set S} (c : IsConnected Y) (away : Y ⊆ (closure D)ᶜ) (t : Y ⊆ U)
    (k : IsCompact K) (l : K ⊆ D) :
    ∃ W, Region W ∧ W ⊆ U ∧ Y ⊆ W ∧ K ⊆ (closure W)ᶜ := by
  classical
  let ι := {N : Set S // N ⊆ D ∧ IsPreconnected (N ∩ U)}
  let N (i : ι) := i.val
  have cover : K ∩ closure U ⊆ ⋃ i, interior (N i) := by
    rintro x ⟨xk,xu⟩
    obtain ⟨V,m,s,b⟩ := r.small xu (d.op.mem_nhds (l xk))
    exact mem_iUnion.mpr ⟨⟨V,s,b⟩,mem_interior_iff_mem_nhds.mpr m⟩
  obtain ⟨s,cov⟩ := (k.inter_right isClosed_closure).elim_finite_subcover
    (fun i => interior (N i)) (fun _ => isOpen_interior) cover
  obtain ⟨y,hy⟩ := c.nonempty
  suffices stmt : ∀ (s : Finset ι) {W : Set S}, Region W → W ⊆ U → Y ⊆ W →
      (∀ i ∈ s, N i ∩ U ⊆ W) →
      K ∩ closure W ⊆ ⋃ i ∈ s, interior (N i) →
      ∃ Z, Region Z ∧ Z ⊆ U ∧ Y ⊆ Z ∧ K ⊆ (closure Z)ᶜ from
    stmt s r Subset.rfl t (fun _ _ => inter_subset_right) cov
  intro fin
  induction fin using Finset.strongInductionOn with
  | _ fin ih =>
    intro W w wu yw active sub
    by_cases ok : K ⊆ (closure W)ᶜ
    · exact ⟨W,w,wu,yw,ok⟩
    obtain ⟨a,ak,ax⟩ := not_subset.mp ok
    have aw : a ∈ closure W := not_not.mp ax
    obtain ⟨i,hi,ni⟩ := mem_iUnion₂.mp (sub ⟨ak,aw⟩)
    obtain ⟨x,xi,xw⟩ := touches aw isOpen_interior ni
    obtain ⟨T,L,R,cut,td,xy⟩ := select_chord w (regular_simply _) d.split d.rim
      (two.mono (fun _ z => ⟨z.1,fun a => z.2 (wu a)⟩))
      ⟨xw,i.property.1 (interior_subset xi)⟩ ⟨yw hy,away hy⟩
    have child {A B : Set S} (a : Region A) (b : Region B) (dis : Disjoint A B)
        (parts : A ∪ B = W \ T) (xa : x ∈ A) (yb : y ∈ B) :
        ∃ Z, Region Z ∧ Z ⊆ U ∧ Y ⊆ Z ∧ K ⊆ (closure Z)ᶜ := by
      have bw : B ⊆ W := subset_union_right.trans (parts.subset.trans sdiff_subset)
      have iy : Y ⊆ B := by
        apply c.isPreconnected.subset_right_of_subset_union a.op b.op dis _ ⟨y,hy,yb⟩
        rw [parts]
        exact fun _ m => ⟨yw m,fun e => away m (frontier_subset_closure (td e))⟩
      let keep (n : ι) := N n ∩ U ⊆ B
      have sm : fin.filter keep ⊂ fin := by
        apply Finset.filter_ssubset.mpr
        exact ⟨i,hi,fun j => disjoint_left.mp dis xa (j ⟨interior_subset xi,wu xw⟩)⟩
      apply ih _ sm b (bw.trans wu) iy (fun n hn => (Finset.mem_filter.mp hn).2)
      rintro z ⟨zk,zb⟩
      obtain ⟨n,ns,nz⟩ := mem_iUnion₂.mp (sub ⟨zk,closure_mono bw zb⟩)
      have both : N n ∩ U ⊆ A ∪ B := by
        rw [parts]
        exact fun _ p => ⟨active n ns p,fun e => d.split.off (n.property.1 p.1) (td e)⟩
      obtain ⟨p,pn,pb⟩ := touches zb isOpen_interior nz
      have kn : keep n := n.property.2.subset_right_of_subset_union a.op b.op dis both
        ⟨p,⟨interior_subset pn,wu (bw pb)⟩,pb⟩
      exact mem_iUnion₂.mpr ⟨n,Finset.mem_filter.mpr ⟨ns,kn⟩,nz⟩
    rcases xy with ⟨h,f⟩|⟨h,f⟩
    · exact child cut.left cut.right cut.dis cut.cover h f
    · exact child cut.right cut.left cut.dis.symm ((union_comm _ _).trans cut.cover) h f

/-- Enlarge a relatively compact Jordan domain to absorb an arbitrary
compact part of a coordinate disk meeting it. -/
theorem Region.absorb [NoncompactSpace S] (a : Region A) (ka : IsCompact (closure A))
    (d : Round D) (m : (A ∩ D).Nonempty) (k : IsCompact K) (l : K ⊆ D) :
    ∃ W, Region W ∧ IsCompact (closure W) ∧ A ⊆ W ∧ K ⊆ W := by
  by_cases inc : A ⊆ D
  · exact ⟨D,d.region,d.compact,inc,l⟩
  have tr : (frontier D ∩ A).Nonempty := by
    by_contra n
    apply inc
    apply a.con.isPreconnected.subset_left_of_subset_union d.op d.split.ob d.split.dis _ m
    rw [d.split.cover]
    exact fun x hx b => n ⟨x,b,hx⟩
  have two : (frontier D \ (closure A)ᶜ).Nontrivial :=
    (two_on_rim d.rim a.op tr).mono (fun x hx => ⟨hx.1,fun h => h (subset_closure hx.2)⟩)
  obtain ⟨Y,c,o,unb⟩ := unbounded_outside (ka.union d.compact)
    (a.con.nonempty.mono (subset_closure.trans subset_union_left))
  obtain ⟨W,w,s,incY,t⟩ := absorb_aux d a.exterior two c
    (fun _ hy q => o hy (.inr q)) (fun _ hy q => o hy (.inl q)) k l
  have nc : ¬ IsCompact (closure W) :=
    fun kw => unb (kw.of_isClosed_subset isClosed_closure (closure_mono incY))
  exact ⟨_,w.exterior,w.compact_across nc,a.swap.symm.subset.trans
    (compl_subset_compl.mpr (closure_mono s)),t⟩

end Surface.Epstein
end

