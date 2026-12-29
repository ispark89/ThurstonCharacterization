/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinOpenSurface
public import Foundations.SurfaceTopology.Epstein.EpsteinPunctured

@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] {A U P : Set S} {f g : ℝ → S}

/-- A closed disk with specified boundary, disjoint from all marked points. -/
def BoundsDiskRel (P A : Set S) : Prop :=
  ∃ k : C(UnitDisk,S), Injective k ∧ k '' {z | ‖z.val‖ = 1} = A ∧ Disjoint (range k) P

omit [T2Space S] in
theorem BoundsDisk.rel {B : Set U} (h : BoundsDisk B) (sub : U ⊆ Pᶜ) :
    BoundsDiskRel P (Subtype.val '' B) := by
  obtain ⟨k,ki,bd⟩ := h
  refine ⟨⟨Subtype.val ∘ k,continuous_subtypeVal.comp k.continuous⟩,
    Subtype.val_injective.comp ki,?_,?_⟩
  · change (Subtype.val ∘ k) '' _ = _
    rw [image_comp,bd]
  · apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩
    exact sub (k z).property

theorem BoundsDiskRel.contract (b : BoundsDiskRel P (range f)) (hf : Simple f) :
    Move P f (fun _ => f 0) := by
  obtain ⟨k,ik,bd,off⟩ := b
  have s : range f ⊆ range k := bd.symm.subset.trans (image_subset_range _ _)
  let v (t : ℝ) : range k := ⟨f t,s (mem_range_self _)⟩
  have hv : Simple v := ⟨hf.cont.subtype_mk _,fun t => Subtype.ext (hf.period t),
    fun s t e => hf.inj s t (congrArg Subtype.val e)⟩
  let e := (k.continuous.isClosedEmbedding ik).isEmbedding.toHomeomorph

  let : ContractibleSpace UnitDisk := (convex_closedBall (0:ℂ) 1).contractibleSpace
    ⟨0,mem_closedBall_self zero_le_one⟩
  let : ContractibleSpace (range k) := e.symm.contractibleSpace
  obtain ⟨H,_,loop,first,last⟩ := simple_null hv
  exact ⟨⟨Subtype.val ∘ H,continuous_subtypeVal.comp H.continuous⟩,
    fun z => disjoint_left.mp off (H z).property,
    fun t => congrArg Subtype.val (loop t),fun s => congrArg Subtype.val (first s),
    fun s => congrArg Subtype.val (last s)⟩

variable [ChartedSpace Plane S]

/-- The disk stays in the component of the complement of the marks
containing the given contraction. -/
theorem theorem_1_7_rel (cl : IsClosed P) (hf : Simple f) {x : S}
    (n : Move P f (fun _ => x)) : BoundsDiskRel P (range f) := by
  let := ChartedSpace.locallyPathConnectedSpace Plane S
  let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,unitInterval.zero_mem⟩)
  obtain ⟨H,av,lp,start,last⟩ := n
  let U := pathComponentIn Pᶜ (H (0,0))
  have sub : range H ⊆ U :=
    (isPathConnected_range H.continuous).subset_pathComponentIn (mem_range_self _)
      (by rintro _ ⟨z,rfl⟩; exact av z)
  have eq : Free Uᶜ f (fun _ => x) :=
    free_iff.mpr (Or.inl ⟨H,fun z t => t (sub (mem_range_self z)),lp,start,last⟩)
  let u : ℝ → U := fun t => ⟨f t,not_not.mp (eq.avoid hf.period t)⟩

  have su : Simple u := ⟨hf.cont.subtype_mk _,fun t => Subtype.ext (hf.period t),
    fun s t h => hf.inj s t (congrArg Subtype.val h)⟩
  let z : U := ⟨x, (show H (1,0) = x from last 0) ▸ sub (mem_range_self (1,0))⟩
  have hu : Move ∅ u (fun _ => z) :=
    ⟨⟨fun v => ⟨H v,sub (mem_range_self _)⟩,H.continuous.subtype_mk _⟩,
      fun _ => notMem_empty _,fun t => Subtype.ext (lp t),
      fun t => Subtype.ext (start t),fun t => Subtype.ext (last t)⟩
  have op : IsOpen U := cl.isOpen_compl.pathComponentIn _
  let := open_surface op
  have := isConnected_iff_connectedSpace.mp
    (isPathConnected_pathComponentIn (show H (0,0) ∈ Pᶜ from av _)).isConnected
  have h := (theorem_1_7 su hu).rel (P := P) pathComponentIn_subset
  rw [← range_comp] at h
  exact h

theorem disk_iff_null_rel (cl : IsClosed P) (hf : Simple f) :
    BoundsDiskRel P (range f) ↔ ∃ x, Move P f (fun _ => x) :=
  ⟨fun h => ⟨_,h.contract hf⟩,fun ⟨_,n⟩ => theorem_1_7_rel cl hf n⟩

end Surface.Epstein
end

