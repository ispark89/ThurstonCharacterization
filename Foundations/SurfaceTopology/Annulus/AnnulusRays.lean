/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.ParallelAnnulus

@[expose] public section
open Surface.Curves
/-! # Two disjoint radial crosscuts of the annulus -/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Annulus
open Pants
variable {P C D : Set Y} {p q : Y}

theorem OuterSides.rays_of_circles (h : OuterSides P C D p q) (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (ec : Disjoint C P) (ed : Disjoint D P) (apart : Disjoint C D) :
    ∃ (x y u v : Y) (l : Path x u) (r : Path y v), Injective l ∧ Injective r ∧
      Disjoint (range l) (range r) ∧ range l ∩ C = {x} ∧ range r ∩ C = {y} ∧
      range l ∩ D = {u} ∧ range r ∩ D = {v} ∧ (range l ∪ range r) ⊆ C ∪ side C q ∧
      Disjoint (range l ∪ range r) (side D q) := by
  have qc := disjoint_right.mp ec h.right
  have qd := disjoint_right.mp ed h.right
  obtain ⟨F,fi,cf,first,last,mid⟩ := radial_crosscuts hc hd apart qc qd h.right_clear
  let a (z : Circle) : Path (F (z,0)) (F (z,1)) := ⟨⟨fun t => F (z,t),cf z⟩,rfl,rfl⟩
  have ai (z : Circle) : Injective (a z) :=
    fun s t eq => congrArg Prod.snd (fi (show F (z,s) = F (z,t) from eq))
  have start (z : Circle) : F (z,0) ∈ C := first.subset ⟨z,rfl⟩
  have cc (z : Circle) : range (a z) ∩ C = {F (z,0)} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨⟨0,rfl⟩,start z⟩)
    rintro _ ⟨⟨t,rfl⟩,ht⟩
    obtain ⟨w,e⟩ := first.symm.subset ht
    have t0 : (0:I) = t := congrArg Prod.snd (fi (show F (w,0) = F (z,t) from e))
    rw [← t0]
    exact rfl
  have dd (z : Circle) : range (a z) ∩ D = {F (z,1)} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨⟨1,rfl⟩,last z⟩)
    rintro _ ⟨⟨t,rfl⟩,ht⟩
    rcases t.property.1.eq_or_lt with e|e
    · rw [show t = 0 from Subtype.ext e.symm] at ht
      exact (disjoint_left.mp apart (start z) ht).elim
    rcases t.property.2.eq_or_lt with b|b
    · rw [show t = 1 from Subtype.ext b]
      exact rfl
    exact ((mid z t e b).2 ht).elim
  have inc (z : Circle) : range (a z) ⊆ C ∪ side C q := by
    rintro _ ⟨t,rfl⟩
    rcases t.property.1.eq_or_lt with e|e
    · rw [show t = 0 from Subtype.ext e.symm]
      exact Or.inl (start z)
    rcases t.property.2.eq_or_lt with b|b
    · rw [show t = 1 from Subtype.ext b]
      exact Or.inr (two_of_circle hc (disjoint_right.mp ec h.left) qc
        (disjoint_right.mp apart (last z))
        (disjoint_right.mp h.apart (mem_connectedComponentIn qd))
        (disjoint_right.mp h.left_clear (last z)))
    exact Or.inr (mid z t e b).1
  have off (z : Circle) : Disjoint (range (a z)) (side D q) := by
    apply disjoint_left.mpr
    rintro _ ⟨t,rfl⟩ m
    rcases t.property.2.eq_or_lt with b|b
    · rw [show t = 1 from Subtype.ext b] at m
      exact side_sub _ _ m (last z)
    have av : a z '' Iio 1 ⊆ Dᶜ := by
      rintro _ ⟨s,hs,rfl⟩ n
      have e : a z s = a z 1 := (dd z).subset ⟨mem_range_self s,n⟩
      exact (show s < (1:I) from hs).ne (ai z e)
    apply disjoint_left.mp h.right_clear _ (start z)
    rw [show side D q = side D (a z t) from connectedComponentIn_eq m]
    exact (isPreconnected_Iio.image (a z) (a z).continuous.continuousOn).subset_connectedComponentIn
      ⟨t,(show t ∈ Iio (1:I) from b),rfl⟩ av ⟨0,zero_lt_one,rfl⟩
  let x : Circle := ⟨1,by simp⟩
  let y : Circle := ⟨-1,mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have ne : x ≠ y := fun h => (by norm_num : (1:ℂ) ≠ -1) (congrArg Subtype.val h)
  refine ⟨_,_,_,_,a x,a y,ai x,ai y,?_,cc x,cc y,dd x,dd y,union_subset (inc x) (inc y),
    disjoint_union_left.mpr ⟨off x,off y⟩⟩
  apply disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨t,eq⟩
  exact ne (congrArg Prod.fst (fi (show F (x,s) = F (y,t) from eq.symm)))

theorem OuterSides.rays (h : OuterSides P C D p q) (ec : EssentialCurve P C)
    (ed : EssentialCurve P D) (apart : Disjoint C D) :
    ∃ (x y u v : Y) (l : Path x u) (r : Path y v), Injective l ∧ Injective r ∧
      Disjoint (range l) (range r) ∧ range l ∩ C = {x} ∧ range r ∩ C = {y} ∧
      range l ∩ D = {u} ∧ range r ∩ D = {v} ∧ (range l ∪ range r) ⊆ C ∪ side C q ∧
      Disjoint (range l ∪ range r) (side D q) :=
  h.rays_of_circles ec.1 ed.1 ec.2.1 ed.2.1 apart

end Surface.Annulus
end
