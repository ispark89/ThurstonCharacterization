/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.EdgeCorridors
public import Foundations.SurfaceTopology.Disk.DiskCrosscut

@[expose] public section
open Set Function Topology Filter Surface
open scoped unitInterval
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S] {P : Set S}

/-- Proper crosscut exchange provides the boundary-fixed local
extension required by the edge assembly. It corrects the entire
parametrized edge, not just its image as a set. -/
theorem IsotopyCell.crosscut_extension (D : IsotopyCell S)
    {x y : S} (a : Path x y)
    (ia : Injective a) (hx : x ∈ frontier D.A) (hy : y ∈ frontier D.A)
    (inside : ∀ t : I, 0 < t.val → t.val < 1 → a t ∈ interior D.A)
    (h : S ≃ₜ S) (fixx : h x = x) (fixy : h y = y)
    (inc : MapsTo h (range a) D.A)
    (inside' : ∀ t : I, 0 < t.val → t.val < 1 → h (a t) ∈ interior D.A) :
    ∃ f : UnitDisk ≃ₜ UnitDisk,
      (∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z) ∧
      ∀ z (hz : z ∈ range a), (D.e (f (D.e.symm ⟨h z,inc hz⟩))).val = z := by
  obtain ⟨u,v,p,q,ip,iq,hu,hv,ins,ins',ep,eq⟩ :=
    proper_crosscut_data D a ia hx hy inside h fixx fixy
      (fun t => inc (mem_range_self t)) inside'
  obtain ⟨f,correct,fix⟩ := disk_crosscut_homeomorph q p iq ip hu hv ins' ins
  refine ⟨f,fix,?_⟩
  rintro _ ⟨t,rfl⟩
  have e : D.e.symm ⟨h (a t),inc (mem_range_self t)⟩ = q t := by
    apply D.e.injective
    rw [D.e.apply_symm_apply]
    exact Subtype.ext (eq t).symm
  rw [e,correct,ep]

/-- Once the vertex pieces have been fixed and disjoint edge
corridors supplied, no further extension hypothesis is needed:
crosscut exchange and facewise Alexander isotopy complete the
relative isotopy. -/
theorem isotopic_of_proper_crosscut_corridors {ι κ : Type} [Finite ι] [Finite κ]
    (D : ι → IsotopyCell S) (E : κ → IsotopyCell S)
    (x y : κ → S) (a : ∀ j, Path (x j) (y j))
    (ia : ∀ j, Injective (a j))
    (h : S ≃ₜ S)
    (cover : ∀ z : S, ∃ i, z ∈ (D i).A)
    (overlap : ∀ i j, i ≠ j →
      (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A)
    (cellmark : ∀ i (z : (D i).A), z.val ∈ P →
      z.val ∈ frontier (D i).A ∨ (D i).e.symm z = diskCenter)
    (hm : ∀ z ∈ P, h z = z)
    (anchors : ∀ i, h ((D i).e diskCenter).val ∈ interior (D i).A)
    (V : Set S) (vf : ∀ z ∈ V, h z = z)
    (skel : ∀ i, frontier (D i).A ⊆ V ∪ ⋃ j, range (a j))
    (avoid : ∀ j, Disjoint (E j).A P)
    (sep : ∀ i j, i ≠ j → Disjoint (interior (E i).A) (range (a j)))
    (sepImage : ∀ i j, i ≠ j → Disjoint (interior (E i).A) (h '' range (a j)))
    (safe : ∀ j, Disjoint (interior (E j).A)
      (h '' (V ∪ range (fun i => ((D i).e diskCenter).val))))
    (hx : ∀ j, x j ∈ frontier (E j).A) (hy : ∀ j, y j ∈ frontier (E j).A)
    (inside : ∀ j (t : I), 0 < t.val → t.val < 1 → a j t ∈ interior (E j).A)
    (fixx : ∀ j, h (x j) = x j) (fixy : ∀ j, h (y j) = y j)
    (inc : ∀ j, MapsTo h (range (a j)) (E j).A)
    (inside' : ∀ j (t : I), 0 < t.val → t.val < 1 → h (a j t) ∈ interior (E j).A) :
    SurfaceIsotopicRel h.toContinuousMap (Homeomorph.refl S).toContinuousMap P := by
  exact isotopic_of_finite_edge_extensions D E (fun j => range (a j)) h
    cover overlap cellmark hm anchors V vf skel avoid sep sepImage safe inc
    (fun j => (E j).crosscut_extension (a j) (ia j) (hx j) (hy j)
      (inside j) h (fixx j) (fixy j) (inc j) (inside' j))

end Surface.Disk
end
