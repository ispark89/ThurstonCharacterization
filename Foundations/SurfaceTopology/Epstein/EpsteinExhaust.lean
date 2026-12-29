/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinAbsorb
public import Foundations.SurfaceTopology.Epstein.EpsteinBrown

/-! # The noncompact case of Epstein's Corollary 1.8

Use Theorem 1.7's compact-side argument to engulf each compact set
in a Jordan disk. Brown's increasing union argument then applies.
-/
@[expose] public section
open Set Function Topology Surface Thurston
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {A B C D U V W K : Set S}

variable [T2Space S] [ChartedSpace Plane S] [SimplyConnectedSpace S] [NoncompactSpace S]

private theorem reach (a : Region A) (ka : IsCompact (closure A)) (x : S) :
    ∃ W, Region W ∧ IsCompact (closure W) ∧ A ⊆ W ∧ x ∈ W := by
  let R := {z | ∃ W, Region W ∧ IsCompact (closure W) ∧ A ⊆ W ∧ z ∈ W}
  have op : IsOpen R := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro p ⟨W,w,k,m,h⟩
    exact Filter.mem_of_superset (w.op.mem_nhds h) (fun _ t => ⟨W,w,k,m,t⟩)
  have cl : IsClosed R := by
    apply isClosed_of_closure_subset
    intro p hp
    obtain ⟨D,d,pd,_⟩ := round_basis (x:=p) (V:=univ) Filter.univ_mem
    obtain ⟨y,yd,W,w,k,m,yw⟩ := touches hp d.op pd
    obtain ⟨V,v,b,e,t⟩ := w.absorb k d ⟨y,yw,yd⟩ isCompact_singleton (singleton_subset_iff.mpr pd)
    exact ⟨V,v,b,m.trans e,t rfl⟩
  obtain ⟨z,za⟩ := a.con.nonempty
  have all : R = univ := IsClopen.eq_univ ⟨cl,op⟩ ⟨z,A,a,ka,Subset.rfl,za⟩
  exact all.symm.subset (mem_univ x)


theorem engulf_jordan (k : IsCompact K) :
    ∃ V, Region V ∧ IsCompact (closure V) ∧ K ⊆ V := by
  classical
  let ι := {T : Set S // IsOpen T ∧ IsCompact (closure T) ∧
    ∃ D : Set S, Round D ∧ closure T ⊆ D}
  let N (i : ι) : Set S := i.val
  have cover : K ⊆ ⋃ i, N i := by
    intro x _
    obtain ⟨D,d,xd,_⟩ := round_basis (x:=x) (V:=univ) Filter.univ_mem
    obtain ⟨T,t,xt,s⟩ := round_basis (d.op.mem_nhds xd)
    exact mem_iUnion.mpr ⟨⟨T,t.op,t.compact,D,d,s⟩,xt⟩
  obtain ⟨s,sub⟩ := k.elim_finite_subcover N (fun i => i.property.1) cover
  suffices stmt : ∀ t : Finset ι, ∃ W, Region W ∧ IsCompact (closure W) ∧
      ⋃ i ∈ t, N i ⊆ W by
    obtain ⟨W,w,b,l⟩ := stmt s
    exact ⟨W,w,b,sub.trans l⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨D,d,_,_⟩ := round_basis (x:=Classical.arbitrary S) (V:=univ) Filter.univ_mem
    exact ⟨D,d.region,d.compact,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨A,a,ka,m⟩ := ih
    obtain ⟨D,d,su⟩ := i.property.2.2
    obtain ⟨x,xd⟩ := d.region.con.nonempty
    obtain ⟨W,w,b,e,xw⟩ := reach a ka x
    obtain ⟨V,v,k,h,l⟩ := w.absorb b d ⟨x,xw,xd⟩ i.property.2.1 su
    refine ⟨V,v,k,?_⟩
    intro x hx
    obtain ⟨j,hj,p⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_insert.mp hj with rfl|q
    · exact l (subset_closure p)
    · exact h (e (m (mem_iUnion₂.mpr ⟨j,q,p⟩)))

theorem engulf_plane (K : Set S) (k : IsCompact K) :
    ∃ f : ℂ → S, IsOpenEmbedding f ∧ K ⊆ range f := by
  obtain ⟨V,v,b,h⟩ := engulf_jordan k
  obtain ⟨f,o,e⟩ := v.chart_of_disk (v.disk (regular_simply _) b)
  exact ⟨f,o,h.trans e.symm.subset⟩

/-- A second countable noncompact simply connected surface without
boundary is homeomorphic to the plane. -/
theorem noncompact_plane (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace Plane X] [SimplyConnectedSpace X] [NoncompactSpace X]
    [SecondCountableTopology X] : Nonempty (X ≃ₜ ℂ) :=
  Brown.plane engulf_plane

end Surface.Epstein
end
open Surface.Epstein
#print axioms noncompact_plane
