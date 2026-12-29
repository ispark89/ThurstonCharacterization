/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRegion
public import Foundations.SurfaceTopology.Epstein.EpsteinRound

/-! # Finite chart induction for Jordan regions -/

@[expose] public section
open HyperbolicSurface.Representatives
open Set Function Topology Surface Thurston Filter
noncomputable section
namespace Surface.Epstein
open Surface.Curves

/-- The induction step needed to remove a single coordinate disk from
a cover. Its two open neighborhoods may overlap. -/
def ReduceCharts (S : Type) [TopologicalSpace S] : Prop :=
  ∀ {U D P Q : Set S}, Region U → RegularOn (closure U) → IsCompact (closure U) →
    Split (frontier D) D (closure D)ᶜ → Jordan (frontier D) →
    (frontier D \ U).Nontrivial → IsOpen P → IsOpen Q →
    closure D ⊆ P → closure U \ D ⊆ Q →
    (∀ {V : Set S}, Region V → V ⊆ U → (closure V ⊆ P ∨ closure V ⊆ Q) →
      IsDiskRegion V) → IsDiskRegion U

variable {S : Type} [TopologicalSpace S] {U D : Set S}

theorem Round.split (h : Round D) : Split (frontier D) D (closure D)ᶜ := by
  refine ⟨h.op,isClosed_closure.isOpen_compl,disjoint_compl_right.mono_left subset_closure,
    ?_,rfl,?_⟩
  · rw [h.op.frontier_eq]
    ext; simp only [mem_union,mem_compl_iff,Set.mem_sdiff]; tauto
  · rw [frontier_compl,frontier,closure_closure,h.regular,h.op.frontier_eq]

/-- A relatively open piece of a Jordan curve containing a point contains a
second point as well. -/
theorem two_on_rim {C O : Set S} (j : Jordan C) (o : IsOpen O)
    (m : (C ∩ O).Nonempty) : (C ∩ O).Nontrivial := by
  let : Nontrivial Circle := ⟨1,-1,by
    intro eq
    have h : (1:ℂ) = -1 := congrArg (fun z : Circle => z.val) eq
    norm_num at h⟩
  obtain ⟨x,hx,ox⟩ := m
  let e := j.some.symm
  obtain ⟨t,ht⟩ := e.surjective ⟨x,hx⟩
  have ot : (e t).val ∈ O := by rw [ht]; exact ox
  have n : (Subtype.val ∘ e) ⁻¹' O ∈ 𝓝[≠] t := mem_nhdsWithin_of_mem_nhds
    ((continuous_subtypeVal.comp e.continuous).continuousAt.preimage_mem_nhds (o.mem_nhds ot))
  obtain ⟨s,os,ne⟩ := Filter.nonempty_of_mem (inter_mem n self_mem_nhdsWithin)
  exact ⟨(e s).val,⟨(e s).property,os⟩,(e t).val,⟨(e t).property,ot⟩,
    fun eq => ne (e.injective (Subtype.ext eq))⟩

private theorem outside_rim (d : Round D) (r : Region U)
    {x p : S} (xD : x ∈ D) (xU : x ∈ frontier U)
    (pD : p ∉ closure D) (pU : p ∉ closure U) : (frontier D \ U).Nontrivial := by
  have ext : x ∈ closure (closure U)ᶜ := by
    rw [closure_compl,r.reg]
    exact fun h => r.split.off h xU
  obtain ⟨z,zd,ze⟩ := touches ext d.op xD
  have m : (frontier D ∩ (closure U)ᶜ).Nonempty := by
    by_contra bad
    have sub : (closure U)ᶜ ⊆ D ∪ (closure D)ᶜ := by
      rw [d.split.cover]
      exact fun y hy n => bad ⟨y,n,hy⟩
    have s := r.extc.isPreconnected.subset_left_of_subset_union d.op d.split.ob
      d.split.dis sub ⟨z,ze,zd⟩
    exact pD (subset_closure (s pU))
  exact (two_on_rim d.rim isClosed_closure.isOpen_compl m).mono
    (fun _ h => ⟨h.1,fun u => h.2 (subset_closure u)⟩)

variable [T2Space S]

/-- Keep a fixed exterior point away from every closed coordinate disk.
This lets the same cover argument apply recursively to subregions. -/
private theorem disk_cover (step : ReduceCharts S) {ι : Type} {p : S} (B : ι → Set S)
    (round : ∀ i, Round (B i)) (away : ∀ i, p ∉ closure (B i))
    (t : Finset ι) (r : Region U) (h : RegularOn (closure U)) (k : IsCompact (closure U))
    (cover : closure U ⊆ ⋃ i ∈ t, B i) : IsDiskRegion U := by
  classical
  induction t using Finset.strongInductionOn generalizing U with
  | _ t ih =>
    obtain ⟨x,hx⟩ := r.rim.con.nonempty
    obtain ⟨i,it,xi⟩ := mem_iUnion₂.mp (cover (frontier_subset_closure hx))
    have pU : p ∉ closure U := by
      intro m
      obtain ⟨j,_,pj⟩ := mem_iUnion₂.mp (cover m)
      exact away j (subset_closure pj)
    let Q := ⋃ j ∈ t.erase i, B j
    have oq : IsOpen Q := isOpen_biUnion (fun j _ => (round j).op)
    have sub : closure U \ B i ⊆ Q := by
      rintro z ⟨zu,zd⟩
      obtain ⟨j,jt,zj⟩ := mem_iUnion₂.mp (cover zu)
      exact mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨fun e => zd (e ▸ zj),jt⟩,zj⟩
    obtain ⟨f,ef,s⟩ := (round i).chart
    apply step r h k (round i).split (round i).rim
      (outside_rim (round i) r xi hx (away i) pU) ef.isOpen_range oq s sub
    intro V v vu side
    have m := closure_mono vu
    have kv := k.of_isClosed_subset isClosed_closure m
    rcases side with l|l
    · exact disk_of_inside v.op v.con v.rim kv ef l
    · exact ih _ (Finset.erase_ssubset it) v (h.mono m) kv l

/-- Reduction to finitely many chart cuts. A piece in one chart is already
a disk by planar Schönflies. The other pieces require fewer charts. -/
theorem disk_finite [ChartedSpace Plane S] (step : ReduceCharts S)
    (r : Region U) (h : RegularOn (closure U)) (k : IsCompact (closure U)) :
    IsDiskRegion U := by
  obtain ⟨p,hp⟩ := r.extc.nonempty
  let ι := {D : Set S // Round D ∧ p ∉ closure D}
  let B (i : ι) := i.val
  have cover : closure U ⊆ ⋃ i, B i := by
    intro x hx
    have m : x ∈ ({p}ᶜ : Set S) := fun e => hp ((show x = p from e) ▸ hx)
    obtain ⟨D,d,xd,s⟩ := round_basis (isOpen_compl_singleton.mem_nhds m)
    exact mem_iUnion.mpr ⟨⟨D,d,fun y => s y rfl⟩,xd⟩
  obtain ⟨t,ht⟩ := k.elim_finite_subcover B (fun i => i.property.1.op) cover
  exact disk_cover step B (fun i => i.property.1) (fun i => i.property.2) t r h k ht

end Surface.Epstein
end
