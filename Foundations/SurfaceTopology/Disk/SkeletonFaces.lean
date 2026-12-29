/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.FiniteDiskIsotopy

@[expose] public section
open Set Surface Thurston Topology Metric Function
noncomputable section
namespace Surface.Disk
variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem IsotopyCell.closed (D : IsotopyCell S) : IsClosed D.A :=
  (isCompact_iff_compactSpace.mpr D.e.compactSpace).isClosed

omit [T2Space S] in
theorem IsotopyCell.interior_iff (D : IsotopyCell S) (z : UnitDisk) :
    (D.e z).val ∈ interior D.A ↔ ‖z.val‖ < 1 := by
  have le := mem_closedBall_zero_iff.mp z.property
  constructor
  · intro h
    exact lt_of_le_of_ne le (fun e => ((D.boundary z).mpr e).2 h)
  · intro h
    by_contra bad
    have b : (D.e z).val ∈ frontier D.A := ⟨subset_closure (D.e z).property,bad⟩
    exact h.ne ((D.boundary z).mp b)

omit [T2Space S] in
/-- The interior of an isotopy cell is a nonempty connected open disk. -/
theorem IsotopyCell.interior_connected (D : IsotopyCell S) : IsConnected (interior D.A) := by
  let f : Metric.ball (0:ℂ) 1 → S := fun z => (D.e ⟨z.val,Metric.ball_subset_closedBall z.property⟩).val
  have cf : Continuous f := continuous_subtypeVal.comp
    (D.e.continuous.comp (continuous_inclusion Metric.ball_subset_closedBall))
  have eq : range f = interior D.A := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (D.interior_iff _).mpr (mem_ball_zero_iff.mp z.property)
    · intro hx
      let z := D.e.symm ⟨x,interior_subset hx⟩
      have e : D.e z = ⟨x,interior_subset hx⟩ := D.e.apply_symm_apply _
      have hz : z.val ∈ Metric.ball (0:ℂ) 1 :=
        mem_ball_zero_iff.mpr ((D.interior_iff z).mp (by rw [e]; exact hx))
      exact ⟨⟨z.val,hz⟩,congrArg Subtype.val e⟩
  rw [← eq]
  let : ConnectedSpace (Metric.ball (0:ℂ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_ball zero_lt_one)
  exact isConnected_range cf

/-- The closed cell is the closure of its interior, using density of the
open unit ball in the closed unit ball. -/
theorem IsotopyCell.regular (D : IsotopyCell S) : closure (interior D.A) = D.A := by
  let B : Set UnitDisk := {z | ‖z.val‖ < 1}
  have ub : (Subtype.val : UnitDisk → ℂ) '' B = Metric.ball (0:ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_ball_zero_iff.mpr hx
    · intro hz
      exact ⟨⟨z,Metric.ball_subset_closedBall hz⟩,mem_ball_zero_iff.mp hz,rfl⟩
  have dense : closure B = univ := by
    apply eq_univ_of_forall
    intro z
    rw [closure_subtype,ub,closure_ball (0:ℂ) one_ne_zero]
    exact z.property
  let f : UnitDisk → S := fun z => (D.e z).val
  have cf : Continuous f := continuous_subtypeVal.comp D.e.continuous
  have eq : f '' B = interior D.A := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (D.interior_iff z).mpr hz
    · intro hx
      obtain ⟨z,e⟩ := D.e.surjective ⟨x,interior_subset hx⟩
      exact ⟨z,(D.interior_iff z).mp (by rw [e]; exact hx),congrArg Subtype.val e⟩
  apply D.closed.closure_interior_subset.antisymm
  rw [← eq]
  have inc := image_closure_subset_closure_image cf (s := B)
  rw [dense] at inc
  intro x hx
  obtain ⟨z,e⟩ := D.e.surjective ⟨x,hx⟩
  exact inc ⟨z,mem_univ _,congrArg Subtype.val e⟩

/-- Fixing the frontier pointwise and taking one interior point into the
same interior forces the entire closed disk to be preserved. This
removes the separate cell-permutation issue in skeleton correction. -/
theorem IsotopyCell.preserved_of_fixed_boundary (D : IsotopyCell S)
    (h : S ≃ₜ S) (fix : ∀ x ∈ frontier D.A, h x = x)
    {x : S} (hx : x ∈ interior D.A) (hh : h x ∈ interior D.A) :
    h '' D.A = D.A := by
  have move (g : S ≃ₜ S) (gf : ∀ x ∈ frontier D.A, g x = x)
      {z : S} (hz : z ∈ interior D.A) (gz : g z ∈ interior D.A) :
      g '' interior D.A ⊆ interior D.A := by
    apply (D.interior_connected.isPreconnected.image _ g.continuous.continuousOn).subset_of_closure_inter_subset
      isOpen_interior ⟨g z,mem_image_of_mem g hz,gz⟩
    rintro w ⟨hw,⟨v,hv,rfl⟩⟩
    rw [D.regular] at hw
    by_contra bad
    have bd : g v ∈ frontier D.A := ⟨subset_closure hw,bad⟩
    have eq : g v = v := g.injective (gf _ bd)
    exact bd.2 (eq.symm ▸ hv)
  have invfix (z : S) (hz : z ∈ frontier D.A) : h.symm z = z :=
    h.symm_apply_eq.mpr (fix z hz).symm
  have a := move h fix hx hh
  have b := move h.symm invfix hh (show h.symm (h x) ∈ interior D.A by simpa using hx)
  have eq : h '' interior D.A = interior D.A := by
    refine a.antisymm ?_
    intro y hy
    exact ⟨h.symm y,b (mem_image_of_mem _ hy),h.apply_symm_apply _⟩
  rw [← D.regular,h.image_closure,eq]

/-- A skeleton-fixed map is relatively isotopically trivial as soon as
each face has one anchor that has not crossed its boundary. The
topological preservation of the cells and fixed overlaps follow from
the stated cellular decomposition. -/
theorem isotopic_of_fixed_cellular_skeleton {ι : Type} [Finite ι]
    {P : Set S} (D : ι → IsotopyCell S) (h : S ≃ₜ S)
    (cover : ∀ x : S, ∃ i, x ∈ (D i).A)
    (overlap : ∀ i j, i ≠ j →
      (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A)
    (fix : ∀ i x, x ∈ frontier (D i).A → h x = x)
    (anchors : ∀ i, h ((D i).e diskCenter).val ∈ interior (D i).A)
    (marks : ∀ x ∈ P, h x = x)
    (cellmark : ∀ i (x : (D i).A), x.val ∈ P →
      x.val ∈ frontier (D i).A ∨ (D i).e.symm x = diskCenter) :
    SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap h.toContinuousMap P := by
  apply finite_disk_restrictions_isotopic D h cover _ fix _ marks cellmark
  · intro i
    exact (D i).preserved_of_fixed_boundary h (fix i)
      (((D i).interior_iff diskCenter).mpr (by simp [diskCenter])) (anchors i)
  · intro i j ne x hi hj
    exact fix i x (overlap i j ne ⟨hi,hj⟩).1

end Surface.Disk
end
