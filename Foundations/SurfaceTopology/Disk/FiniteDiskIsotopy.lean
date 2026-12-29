/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.RelativeDiskIsotopy

@[expose] public section
/-! # Relative isotopy after fixing a finite disk decomposition

The topological input is a finite family of closed disks; their
pairwise intersections consist of fixed points. A disk can contain
one marked point in its interior. This proves the final cellular step
of an isotopy argument, without assuming that a general small
homeomorphism can already be made cellular. -/
open Set Function Surface Thurston Topology Complex
open scoped unitInterval
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S] {P : Set S}

/-- A parametrized disk and its exact boundary. -/
structure IsotopyCell (S : Type) [TopologicalSpace S] where
  A : Set S
  e : UnitDisk ≃ₜ A
  boundary : ∀ z : UnitDisk, (e z).val ∈ frontier A ↔ ‖z.val‖ = 1

/-- If a homeomorphism preserves a disk and fixes its boundary, and
all marks there are on the boundary or its center, its restriction
extends by the identity to a relatively isotopically trivial map. -/
theorem IsotopyCell.restrict_isotopic (D : IsotopyCell S) (h : S ≃ₜ S)
    (pres : h '' D.A = D.A) (fixed : ∀ x ∈ frontier D.A, h x = x)
    (marks : ∀ x ∈ P, h x = x)
    (cellmark : ∀ x : D.A, x.val ∈ P →
      x.val ∈ frontier D.A ∨ D.e.symm x = diskCenter) :
    ∃ v : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap v.toContinuousMap P ∧
      (∀ x ∈ D.A, v x = h x) ∧ ∀ x ∉ D.A, v x = x := by
  let w : D.A ≃ₜ D.A := (h.image D.A).trans (Homeomorph.setCongr pres)
  let f : UnitDisk ≃ₜ UnitDisk := D.e.trans (w.trans D.e.symm)
  have wf (z : UnitDisk) : D.e (f z) = w (D.e z) := by
    change D.e (D.e.symm (w (D.e z))) = _
    exact D.e.apply_symm_apply _
  have hf (z : UnitDisk) : (D.e (f z)).val = h (D.e z).val :=
    (congrArg Subtype.val (wf z)).trans rfl
  have fix (z : UnitDisk) (hz : ‖z.val‖ = 1) : f z = z := by
    apply D.e.injective
    apply Subtype.ext
    exact (hf z).trans (fixed _ ((D.boundary z).mpr hz))
  have fix0 (hz : (D.e diskCenter).val ∈ P) : f diskCenter = diskCenter := by
    apply D.e.injective
    apply Subtype.ext
    exact (hf diskCenter).trans (marks _ hz)
  obtain ⟨v,iso,eq,off⟩ := disk_supported_isotopy_relative (P := P) D.e
    (fun z => (D.boundary z).mp) f fix cellmark fix0
  refine ⟨v,iso,?_,off⟩
  intro x hx
  let z := D.e.symm ⟨x,hx⟩
  have ez : D.e z = ⟨x,hx⟩ := D.e.apply_symm_apply _
  have e := (eq z).trans (hf z)
  rwa [ez] at e

/-- Finite patching: if each disk restriction has been corrected
relative to the marks, the whole map is relatively isotopic to the
identity. The overlap condition allows boundary edges and vertices. -/
theorem finite_disk_restrictions_isotopic {ι : Type} [Finite ι]
    (D : ι → IsotopyCell S) (h : S ≃ₜ S)
    (cover : ∀ x : S, ∃ i, x ∈ (D i).A)
    (pres : ∀ i, h '' (D i).A = (D i).A)
    (boundary : ∀ i x, x ∈ frontier (D i).A → h x = x)
    (overlap : ∀ i j, i ≠ j → ∀ x, x ∈ (D i).A → x ∈ (D j).A → h x = x)
    (marks : ∀ x ∈ P, h x = x)
    (cellmark : ∀ i (x : (D i).A), x.val ∈ P →
      x.val ∈ frontier (D i).A ∨ (D i).e.symm x = diskCenter) :
    SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap h.toContinuousMap P := by
  classical
  let := Fintype.ofFinite ι
  have hi (i : ι) (x : S) : h x ∈ (D i).A ↔ x ∈ (D i).A := by
    constructor
    · intro hx
      rw [← pres i] at hx
      obtain ⟨y,hy,e⟩ := hx
      exact h.injective e ▸ hy
    · intro hx
      rw [← pres i]
      exact mem_image_of_mem h hx
  have build (F : Finset ι) :
      ∃ v : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap v.toContinuousMap P ∧
        (∀ x, (∃ i ∈ F, x ∈ (D i).A) → v x = h x) ∧
        ∀ x, (∀ i ∈ F, x ∉ (D i).A) → v x = x := by
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl S,⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => (Homeomorph.refl S).isHomeomorph⟩,
        by simp,by simp⟩
    | @insert i F ni ih =>
      obtain ⟨v,iv,agree,off⟩ := ih
      obtain ⟨u,iu,ui,uo⟩ := (D i).restrict_isotopic h (pres i) (boundary i) marks (cellmark i)
      have pth : SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap
          (v.trans u).toContinuousMap P := by
        have st := iv.postcomp u
        change SurfaceIsotopicRel u.toContinuousMap (v.trans u).toContinuousMap P at st
        exact iu.trans st
      refine ⟨v.trans u,pth,?_,?_⟩
      · intro x ex
        by_cases old : ∃ j ∈ F, x ∈ (D j).A
        · change u (v x) = h x
          rw [agree x old]
          by_cases xi : h x ∈ (D i).A
          · obtain ⟨j,hj,xj⟩ := old
            have ej : i ≠ j := fun eq => ni (eq.symm ▸ hj)
            have hx := overlap i j ej x ((hi i x).mp xi) xj
            rw [ui _ xi,hx,hx]
          · exact uo _ xi
        · have xi : x ∈ (D i).A := by
            obtain ⟨j,hj,xj⟩ := ex
            rcases Finset.mem_insert.mp hj with rfl|hj
            · exact xj
            · exact False.elim (old ⟨j,hj,xj⟩)
          change u (v x) = h x
          rw [off x (fun j hj xj => old ⟨j,hj,xj⟩),ui _ xi]
      · intro x miss
        change u (v x) = x
        rw [off x (fun j hj => miss j (Finset.mem_insert_of_mem hj))]
        exact uo x (miss i (Finset.mem_insert_self _ _))
  obtain ⟨v,iso,agree,_⟩ := build Finset.univ
  have eq : v = h := by
    ext x
    obtain ⟨i,hx⟩ := cover x
    exact agree x ⟨i,Finset.mem_univ _,hx⟩
  rwa [eq] at iso

end Surface.Disk
end
