/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.MarkedRiemannSurface

@[expose] public section

/-! # Change of parameters and inverse markings in relative isotopies -/
open Set

theorem SurfaceIsotopicRel.precomposeHomeo {A B X : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] {u v : ContinuousMap B X} {P : Set A} {Q : Set B}
    (h : SurfaceIsotopicRel u v Q) (a : A ≃ₜ B) (pa : Set.MapsTo a P Q) :
    SurfaceIsotopicRel (u.comp a.toContinuousMap) (v.comp a.toContinuousMap) P := by
  obtain ⟨H, hh⟩ := h
  let K : ContinuousMap.HomotopyRel (u.comp a.toContinuousMap) (v.comp a.toContinuousMap) P :=
    { toHomotopy := H.toHomotopy.compContinuousMap a.toContinuousMap
      prop' := fun t _ hx => H.eq_fst t (pa hx) }
  exact ⟨K, fun t => (hh t).comp a.isHomeomorph⟩

variable {S T X : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace X]
  {P : Set S} {Q : Set T} {a b : S ≃ₜ T}

/-- Change the reference surface of an isotopy using the inverse marking. -/
theorem SurfaceIsotopicRel.precompMarking {f g : ContinuousMap S X}
    (iso : SurfaceIsotopicRel f g P) (a : S ≃ₜ T) (pa : a '' P = Q) :
    SurfaceIsotopicRel (f.comp a.symm.toContinuousMap) (g.comp a.symm.toContinuousMap) Q := by
  apply iso.precomposeHomeo
  rw [← pa, a.image_eq_preimage_symm]
  exact fun _ hx => hx

theorem SurfaceIsotopicRel.image_marking
    (iso : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap P) (pa : a '' P = Q) :
    b '' P = Q := by
  obtain ⟨H, _⟩ := iso
  exact (Set.image_congr (f := b) (g := a)
    (fun x hx => (H.eq_fst 1 hx).symm.trans (H.apply_one x))).trans pa

/-- To obtain an isotopy of inverse markings we only need to precompose and
postcompose by fixed homeomorphisms, then reverse the time parameter. -/
theorem SurfaceIsotopicRel.inverse_marking
    (iso : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap P) (pa : a '' P = Q) :
    SurfaceIsotopicRel b.symm.toContinuousMap a.symm.toContinuousMap Q := by
  have h := (iso.postcomp b.symm).precompMarking a pa
  have left : (b.symm.toContinuousMap.comp b.toContinuousMap).comp a.symm.toContinuousMap =
      a.symm.toContinuousMap := by ext x; exact b.symm_apply_apply _
  have right : (b.symm.toContinuousMap.comp a.toContinuousMap).comp a.symm.toContinuousMap =
      b.symm.toContinuousMap := by ext x; exact congrArg b.symm (a.apply_symm_apply x)
  rw [left, right] at h
  obtain ⟨H, hH⟩ := h
  exact ⟨H.symm, fun t => hH (unitInterval.symm t)⟩
