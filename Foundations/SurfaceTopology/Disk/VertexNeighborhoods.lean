/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.EdgeCorridors

@[expose] public section
open Set Function Metric Topology Filter Surface
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S] {P V Q : Set S}

/-- Pairwise disjoint nested vertex disks, with arbitrary closed
protected set away from the vertices. The outer disk can contain a
mark only at its center. Compact-open closeness sends every inner
disk into the interior of its corresponding outer disk. -/
theorem nested_vertex_disks (fin : P.Finite) (fv : V.Finite)
    (qcl : IsClosed Q) (vq : Disjoint V Q) :
    ∃ (outer inner : V → IsotopyCell S),
      (∀ i j, i ≠ j → Disjoint (outer i).A (outer j).A) ∧
      (∀ i, Disjoint (outer i).A Q) ∧
      (∀ i, i.val ∈ interior (inner i).A ∧ (inner i).A ⊆ interior (outer i).A) ∧
      (∀ i, ((outer i).e diskCenter).val = i.val) ∧
      (∀ i (z : (outer i).A), z.val ∈ P → (outer i).e.symm z = diskCenter) ∧
      (∀ᶠ f : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
        ∀ i, MapsTo f (inner i).A (interior (outer i).A)) := by
  classical
  obtain ⟨U,hU,dis⟩ := fv.t2_separation
  let W (i : V) := U i.val \ Q
  have wo (i : V) : IsOpen (W i) := (hU _).2.sdiff qcl
  have wm (i : V) : i.val ∈ W i := ⟨(hU _).1,fun h => disjoint_left.mp vq i.property h⟩
  choose outer outIn outSub outMark outCenter using fun i : V => marked_cell_basis fin (wo i) (wm i)
  choose inner inIn inSub inMark inCenter using fun i : V =>
    marked_cell_basis fin isOpen_interior (outIn i)
  have odis (i j : V) (ne : i ≠ j) : Disjoint (outer i).A (outer j).A :=
    (dis i.property j.property (fun h => ne (Subtype.ext h))).mono
      ((outSub i).trans sdiff_subset) ((outSub j).trans sdiff_subset)
  have qdis (i : V) : Disjoint (outer i).A Q :=
    disjoint_left.mpr fun _ hx hq => (outSub i hx).2 hq
  let := fv.fintype
  refine ⟨outer,inner,odis,qdis,fun i => ⟨inIn i,inSub i⟩,outCenter,outMark,?_⟩
  exact eventually_all.mpr fun i => ContinuousMap.eventually_mapsTo
    (isCompact_iff_compactSpace.mpr (inner i).e.compactSpace) isOpen_interior (inSub i)

omit [ChartedSpace Plane S] in
/-- Simultaneous correction of entire vertex neighborhoods, once a
boundary-fixed local extension of their inverse embeddings is supplied
on the outer disks. The center mark, if present, is automatically fixed
throughout the Alexander isotopies. Pairwise support separation follows
from the nested-disk placement, not an additional constraint on the
extensions. -/
theorem finite_vertex_neighborhood_correction_of_extensions {ι : Type} [Finite ι]
    (outer inner : ι → IsotopyCell S) (h : S ≃ₜ S)
    (hm : ∀ x ∈ P, h x = x)
    (dis : ∀ i j, i ≠ j → Disjoint (outer i).A (outer j).A)
    (sub : ∀ i, (inner i).A ⊆ (outer i).A)
    (cin : ∀ i, ((outer i).e diskCenter).val ∈ (inner i).A)
    (marks : ∀ i (z : (outer i).A), z.val ∈ P → (outer i).e.symm z = diskCenter)
    (inc : ∀ i, MapsTo h (inner i).A (outer i).A)
    (safe : ∀ i, Disjoint (outer i).A (h '' Q))
    (extensions : ∀ i, ∃ f : UnitDisk ≃ₜ UnitDisk,
      (∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z) ∧
      ∀ x (hx : x ∈ (inner i).A),
        ((outer i).e (f ((outer i).e.symm ⟨h x,inc i hx⟩))).val = x) :
    ∃ k : S ≃ₜ S, SurfaceIsotopicRel h.toContinuousMap k.toContinuousMap P ∧
      (∀ x ∈ P, k x = x) ∧ (∀ i x, x ∈ (inner i).A → k x = x) ∧
      ∀ x ∈ Q, k x = h x := by
  refine finite_supported_edge_correction (fun i => (inner i).A) (fun i => (outer i).A)
    h hm (fun i j ne => (dis i j ne).mono_right (sub j)) ?_ safe ?_
  · intro i j ne
    exact (dis i j ne).mono_right (mapsTo_iff_image_subset.mp (inc j))
  · intro i
    obtain ⟨f,ff,fc⟩ := extensions i
    have centerFix (hp : ((outer i).e diskCenter).val ∈ P) : f diskCenter = diskCenter := by
      let x := ((outer i).e diskCenter).val
      have hx := cin i
      have he := fc x hx
      rw [show (⟨h x,inc i hx⟩ : (outer i).A) = (outer i).e diskCenter from Subtype.ext (hm x hp),
        (outer i).e.symm_apply_apply] at he
      exact (outer i).e.injective (Subtype.ext he)
    obtain ⟨u,iso,key,off⟩ := disk_supported_isotopy_relative (P := P) (outer i).e
      (fun z => ((outer i).boundary z).mp) f ff (fun z hz => Or.inr (marks i z hz)) centerFix
    refine ⟨u,iso,?_,?_,off⟩
    · intro x hx
      have eq := key ((outer i).e.symm ⟨h x,inc i hx⟩)
      rw [(outer i).e.apply_symm_apply] at eq
      exact eq.trans (fc x hx)
    · intro x hx
      obtain ⟨H,_⟩ := iso
      exact (H.apply_one x).symm.trans (H.eq_fst 1 hx)

end Surface.Disk
end
