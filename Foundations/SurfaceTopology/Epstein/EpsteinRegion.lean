/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinWall
public import Foundations.SurfaceTopology.Epstein.EpsteinLocalJordan
public import Foundations.SurfaceTopology.Epstein.EpsteinSide
@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {A B C D U V W : Set S}


theorem Jordan.con (h : Jordan C) : IsConnected C :=
  by
    have h' := isConnected_range (continuous_subtypeVal.comp h.some.symm.continuous)
    rwa [range_comp,h.some.symm.surjective.range_eq,image_univ,Subtype.range_val] at h'

theorem Jordan.compact (h : Jordan C) : IsCompact C :=
  isCompact_iff_compactSpace.mpr h.some.symm.compactSpace

theorem Split.symm (h : Split C A B) : Split C B A :=
  ⟨h.ob,h.oa,h.dis.symm,(union_comm _ _).trans h.cover,h.fb,h.fa⟩
theorem Split.cls (h : Split C A B) : closure A = Bᶜ := by
  rw [closure_eq_self_union_frontier,h.fa]
  ext x
  constructor
  · rintro (a|c) b
    · exact disjoint_left.mp h.dis a b
    · exact h.cover.subset (Or.inr b) c
  · intro n
    by_cases m : x ∈ C
    · exact Or.inr m
    exact Or.inl ((h.cover.symm.subset m).resolve_right n)
theorem Split.off (h : Split C A B) : A ⊆ Cᶜ :=
  subset_union_left.trans h.cover.subset

theorem Split.ie (h : Split C A B) : interior (closure A) = A := by
  rw [h.cls,interior_compl,h.symm.cls,compl_compl]

theorem touches {x : S} (hx : x ∈ closure A) (op : IsOpen V) (v : x ∈ V) :
    (V ∩ A).Nonempty := mem_closure_iff.mp hx V op v

theorem choose_side (q : IsPreconnected U) (a : IsOpen A) (b : IsOpen B)
    (d : Disjoint A B) (s : U ⊆ A ∪ B) : U ⊆ A ∨ U ⊆ B := by
  by_cases h : (U ∩ A).Nonempty
  · exact Or.inl (q.subset_left_of_subset_union a b d s h)
  · exact Or.inr (fun z hz => (s hz).resolve_left (fun m => h ⟨z,hz,m⟩))

def IsDiskRegion (U : Set S) := Nonempty (UnitDisk ≃ₜ ↥(closure U))

structure Region (U : Set S) : Prop where
  op : IsOpen U
  con : IsConnected U
  extc : IsConnected (closure U)ᶜ
  rim : Jordan (frontier U)
  reg : interior (closure U) = U

theorem Region.split (r : Region U) : Split (frontier U) U (closure U)ᶜ := by
  refine ⟨r.op,isClosed_closure.isOpen_compl,disjoint_compl_right.mono_left subset_closure,
    ?_,rfl,?_⟩
  · rw [r.op.frontier_eq]
    ext; simp only [mem_union,mem_compl_iff,Set.mem_sdiff]; tauto
  · rw [frontier_compl,frontier,closure_closure,r.reg,r.op.frontier_eq]

theorem Split.region (s : Split C A B) (a : IsConnected A) (b : IsConnected B)
    (c : Jordan C) : Region A :=
  ⟨s.oa,a,by rwa [s.cls,compl_compl],by rwa [s.fa],s.ie⟩

def RegularOn (N : Set S) : Prop :=
  ∀ ⦃C : Set S⦄, Jordan C → C ⊆ N → ∃ A B, Split C A B ∧ IsConnected A ∧ IsConnected B

theorem RegularOn.mono {N M : Set S} (h : RegularOn N) (s : M ⊆ N) : RegularOn M :=
  fun _ c a => h c (a.trans s)

theorem Split.match_sides (s : Split C A B) (a : IsPreconnected U) (b : IsPreconnected V)
    (m : U ∪ V ⊆ Cᶜ) {x : S} (hx : x ∈ C) (n : U ∪ V ∈ 𝓝[Cᶜ] x) :
    (U ⊆ A ∧ V ⊆ B) ∨ (U ⊆ B ∧ V ⊆ A) := by
  have hit {E F : Set S} (h : Split C E F) : ((U ∪ V) ∩ E).Nonempty := by
    obtain ⟨O,op,v,ho⟩ := mem_nhdsWithin.mp n
    obtain ⟨z,k,l⟩ := touches (show x ∈ closure E from
      frontier_subset_closure (h.fa.symm.subset hx)) op v
    exact ⟨z,ho ⟨k,h.off l⟩,l⟩
  rw [← s.cover] at m
  rcases choose_side a s.oa s.ob s.dis (subset_union_left.trans m) with p|p <;>
    rcases choose_side b s.oa s.ob s.dis (subset_union_right.trans m) with q|q
  · obtain ⟨z,k,l⟩ := hit s.symm
    exact (disjoint_left.mp s.dis (union_subset p q k) l).elim
  · exact Or.inl ⟨p,q⟩
  · exact Or.inr ⟨p,q⟩
  obtain ⟨z,k,l⟩ := hit s
  exact (disjoint_left.mp s.dis l (union_subset p q k)).elim

variable [T2Space S] [ChartedSpace Plane S]

theorem Jordan.sides (j : Jordan C) : LocalSides C := fun _ h _ n => local_jordan j h n

theorem Region.small (r : Region U) {x : S} (m : x ∈ closure U)
    {O : Set S} (nb : O ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ O ∧ IsPreconnected (V ∩ U) := by
  by_cases t : x ∈ U
  · let := ChartedSpace.locallyConnectedSpace Plane S
    obtain ⟨V,⟨o,v,c⟩,s⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
      (inter_mem nb (r.op.mem_nhds t))
    change V ⊆ O ∩ U at s
    refine ⟨V,o.mem_nhds v,s.trans inter_subset_left,?_⟩
    rw [inter_eq_self_of_subset_left (s.trans inter_subset_right)]
    exact c.isPreconnected
  have fx : x ∈ frontier U := ⟨m,fun h => t (interior_subset h)⟩
  obtain ⟨V,E,F,o,v,sub,_,_,a,b,_,p,_,_⟩ := r.rim.sides fx nb
  have h := r.split.match_sides a.isPreconnected b.isPreconnected
    (by rw [p]; exact fun _ k => k.2) fx (by rw [p,sdiff_eq,inter_comm]; exact inter_mem_nhdsWithin _ (o.mem_nhds v))
  have eq {A B : Set S} (un : A ∪ B = V \ frontier U) (l : A ⊆ U)
      (w : B ⊆ (closure U)ᶜ) : V ∩ U = A := by
    ext y
    exact ⟨fun i => (un.symm.subset ⟨i.1,r.split.off i.2⟩).resolve_right
      (fun k => w k (subset_closure i.2)),fun i => ⟨(un.subset (Or.inl i)).1,l i⟩⟩
  refine ⟨V,o.mem_nhds v,sub,?_⟩
  rcases h with ⟨l,k⟩|⟨l,k⟩
  · rw [eq p l k]; exact a.isPreconnected
  · rw [eq ((union_comm _ _).trans p) k l]; exact b.isPreconnected

end Surface.Epstein
end

