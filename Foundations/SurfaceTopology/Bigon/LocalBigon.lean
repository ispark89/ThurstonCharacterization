/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.DiskCrosscut
public import Mathlib.Analysis.Convex.StrictConvexSpace

@[expose] public section
open Surface.Disk Surface.Curves
/-! # Topological bigon removal in a marked surface

An embedded disk contains two proper crosscuts. The endpoint condition
states that the straight chords of the unit disk with those endpoints
are disjoint (the endpoints do not alternate). All intersections in
the disk can then be removed by a supported ambient isotopy. In
particular this removes the two intersections of an empty bigon in
such a disk. The ambient surface need not be compact or orientable.
-/
open Set Function Surface Thurston Topology
open scoped unitInterval Convex
noncomputable section
namespace Surface.Bigon

private theorem disk_chord (x y : UnitDisk) (ne : x ≠ y) :
    ∃ a : Path x y, Injective a ∧
      (∀ t : I, 0 < t.val → t.val < 1 → ‖(a t).val‖ < 1) ∧
      (∀ t, (a t).val ∈ segment ℝ x.val y.val) := by
  have n : x.val ≠ y.val := fun h => ne (Subtype.ext h)
  let c := Path.segment x.val y.val
  have sub (t : I) : c t ∈ UnitDisk :=
    (convex_closedBall (0:ℂ) 1).segment_subset x.property y.property
      (lineMap_mem_segment ℝ _ _ t.property)
  let a : Path x y := ⟨⟨fun t => ⟨c t,sub t⟩,c.continuous.subtype_mk _⟩,
    Subtype.ext c.source,Subtype.ext c.target⟩
  refine ⟨a,fun t s eq => (Path.segment_injective_of_ne n) (congrArg Subtype.val eq),?_,?_⟩
  · intro t ht hu
    have h := (strictConvex_closedBall ℝ (0:ℂ) 1).openSegment_subset x.property y.property n
      (lineMap_mem_openSegment ℝ x.val y.val ⟨ht,hu⟩)
    rw [interior_closedBall _ one_ne_zero] at h
    change ‖(AffineMap.lineMap x.val y.val) t.val‖ < 1
    simpa only [Metric.mem_ball,dist_zero_right] using h
  · exact fun t => lineMap_mem_segment ℝ _ _ t.property

/-- A crosscut with endpoints on a common side of the other crosscut
can be replaced by a disjoint proper crosscut. The endpoint condition
is expressed by the disjointness of straight chords. -/
theorem disk_crosscut_detour {x y v w : UnitDisk}
    (a : Path x y) (b : Path v w) (ia : Injective a) (ib : Injective b)
    (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1)
    (hv : ‖v.val‖ = 1) (hw : ‖w.val‖ = 1)
    (inb : ∀ t : I, 0 < t.val → t.val < 1 → ‖(b t).val‖ < 1)
    (sep : Disjoint (segment ℝ x.val y.val) (segment ℝ v.val w.val)) :
    ∃ d : Path x y, Injective d ∧
      (∀ t : I, 0 < t.val → t.val < 1 → ‖(d t).val‖ < 1) ∧ Disjoint (range d) (range b) := by
  have xy : x ≠ y := fun h => zero_ne_one (ia (a.source.trans (h.trans a.target.symm)))
  have vw : v ≠ w := fun h => zero_ne_one (ib (b.source.trans (h.trans b.target.symm)))
  obtain ⟨c,ic,ci,cr⟩ := disk_chord v w vw
  obtain ⟨f,hf,fix⟩ := disk_crosscut_homeomorph b c ib ic hv hw inb ci
  obtain ⟨k,ik,ki,kr⟩ := disk_chord x y xy
  let d : Path x y := ⟨⟨fun t => f.symm (k t),f.symm.continuous.comp k.continuous⟩,
    (congrArg f.symm k.source).trans (f.symm_apply_eq.mpr (fix x hx).symm),
    (congrArg f.symm k.target).trans (f.symm_apply_eq.mpr (fix y hy).symm)⟩
  refine ⟨d,f.symm.injective.comp ik,?_,?_⟩
  · intro t ht hu
    have le : ‖(d t).val‖ ≤ 1 := by
      have m : (d t).val ∈ Metric.closedBall (0:ℂ) 1 := (d t).property
      simpa only [Metric.mem_closedBall,dist_zero_right] using m
    refine lt_of_le_of_ne le ?_
    intro eq
    have h := fix (d t) eq
    have h' : f (d t) = k t := f.apply_symm_apply _
    exact (ki t ht hu).ne (by rw [← h',h,eq])
  · apply disjoint_left.mpr
    rintro z ⟨s,rfl⟩ ⟨t,h⟩
    have h' : k s = c t := by
      rw [← hf t,h]
      exact (f.apply_symm_apply _).symm
    exact disjoint_left.mp sep (kr s) (h'.symm ▸ cr t)

/-- Remove every intersection of the two proper crosscuts in the
chosen unmarked disk, preserving every intersection outside it.
The theorem holds in any Hausdorff ambient space. -/
theorem _root_.Surface.Bigon.surface_bigon_removal {S : Type} [TopologicalSpace S] [T2Space S]
    {A P C D : Set S} (e : UnitDisk ≃ₜ A) (av : Disjoint A P)
    (bd : ∀ z : UnitDisk, (e z).val ∈ frontier A → ‖z.val‖ = 1)
    {x y v w : UnitDisk} (a : Path x y) (b : Path v w)
    (ia : Injective a) (ib : Injective b)
    (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1) (hv : ‖v.val‖ = 1) (hw : ‖w.val‖ = 1)
    (ina : ∀ t : I, 0 < t.val → t.val < 1 → ‖(a t).val‖ < 1)
    (inb : ∀ t : I, 0 < t.val → t.val < 1 → ‖(b t).val‖ < 1)
    (sep : Disjoint (segment ℝ x.val y.val) (segment ℝ v.val w.val))
    (ca : C ∩ A = range (fun t : I => (e (a t)).val))
    (db : D ∩ A = range (fun t : I => (e (b t)).val)) :
    ∃ u : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap u.toContinuousMap P ∧
      (∀ z ∉ A, u z = z) ∧ (u '' C) ∩ D = (C ∩ D) \ A := by
  obtain ⟨d,id',di,off⟩ := disk_crosscut_detour a b ia ib hx hy hv hw inb sep
  obtain ⟨u,iso,move,fixed,_⟩ := Surface.Bigon.surface_disk_arc_exchange e av bd a d ia id' hx hy ina di
  refine ⟨u,iso,fixed,?_⟩
  ext z
  constructor
  · rintro ⟨⟨s,sc,rfl⟩,sd⟩
    by_cases h : s ∈ A
    · obtain ⟨t,ht⟩ := ca.subset ⟨sc,h⟩
      have eq : u s = (e (d t)).val := by rw [← ht,move]
      obtain ⟨r,hr⟩ := db.subset ⟨sd,eq.symm ▸ (e (d t)).property⟩
      exact (disjoint_left.mp off (mem_range_self t)
        ⟨r,e.injective (Subtype.ext (hr.trans eq))⟩).elim
    · rw [fixed s h] at sd ⊢
      exact ⟨⟨sc,sd⟩,h⟩
  · rintro ⟨⟨zc,zd⟩,za⟩
    exact ⟨⟨z,zc,fixed z za⟩,zd⟩

end Surface.Bigon
end
