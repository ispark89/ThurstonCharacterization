/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinDescent
public import Foundations.SurfaceTopology.Epstein.EpsteinSeparation

/-!
# From a spherical capped component to a disk in the original surface

An auxiliary rim just outside the band is a Jordan curve in the
punctured spherical component. Fill it there, uncap the resulting disk,
then slide the boundary through the two adjacent bands to the core.
-/
@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Bigon Surface.Disk
open Set Function Topology Surface Thurston Thurston.Sphere
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S]

/-- On a sphere, the disk bounded by a Jordan curve can be chosen to
avoid any specified point outside the curve. -/
theorem sphere_disk_avoiding [T2Space S] (s : S ≃ₜ OnePoint ℂ)
    {j : Circle → S} (cj : Continuous j) (ij : Injective j) {p : S} (off : p ∉ range j) :
    ∃ k : C(UnitDisk,S), Injective k ∧ k '' {z | ‖z.val‖ = 1} = range j ∧ p ∉ range k := by
  obtain ⟨T,_,atInf⟩ := send_to_infty (s p)
  let a := s.trans T
  let f := a.symm ∘ (OnePoint.some : ℂ → OnePoint ℂ)
  have ef : IsEmbedding f := a.symm.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  have outside : p ∉ range f := by
    rintro ⟨z,hz⟩
    exact OnePoint.coe_ne_infty z ((a.symm_apply_eq.mp hz).trans atInf)
  let e := (cj.isClosedEmbedding ij).isEmbedding.toHomeomorph
  have sub : range (walk e) ⊆ range f := by
    rw [walk_range]
    intro y hy
    have ne : a y ≠ ∞ := fun h => off (a.injective (h.trans atInf.symm) ▸ hy)
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp ne
    exact ⟨z,a.symm_apply_eq.mpr hz⟩
  obtain ⟨k,ki,kb,ks⟩ := disk_in_patch ef.toHomeomorph (walk_simple e) sub
  rw [walk_range] at kb
  exact ⟨k,ki,kb,fun h => outside (ks h)⟩

theorem BoundsDisk.of_isotopic {P A B : Set S} (h : BoundsDisk A) (iso : CurveIsotopic P A B) :
    BoundsDisk B := by
  obtain ⟨k,ki,kb⟩ := h
  obtain ⟨u,_,eq⟩ := iso
  refine ⟨⟨u ∘ k,u.continuous.comp k.continuous⟩,u.injective.comp ki,?_⟩
  change (u ∘ k) '' _ = _
  rw [image_comp,kb,eq]

namespace Cut
variable [T2Space S] [ChartedSpace Plane S] (D : Cut S)

theorem level_isotopy : CurveIsotopic ∅ (D.level 0) (D.level 1) :=
  surface_annulus_boundary_isotopic_general
    (D.b.continuous.isClosedEmbedding D.inj).isEmbedding.toHomeomorph
    isClosed_empty (disjoint_empty _)

/-- A spherical capped component containing exactly one pole gives a
disk bounded by the original core, including on a non-simply connected
ambient surface. -/
theorem disk_of_spherical_pole_apart (i : Bool)
    (apart : ¬ Joined (D.cap false) (D.cap true))
    (s : Nonempty (↥(pathComponent (D.cap i)) ≃ₜ OnePoint ℂ)) :
    BoundsDisk (D.level mid) := by
  let := D.caps.hausdorff
  let Y := pathComponent (D.cap i)
  let p : Y := ⟨_,mem_pathComponent_self _⟩
  obtain ⟨E,same,_,meet,_⟩ := D.exterior_band isClosed_empty (disjoint_empty _) i
  have rim (z : Circle) : ∃ w, (D.edge i w).val = E.b (z,0) := by
    change E.b (z,0) ∈ D.level (if i then 1 else 0)
    rw [← same]; exact ⟨z,rfl⟩
  have ext (a : Circle × I) : E.b a ∈ D.extSet := by
    by_cases h : E.b a ∈ range D.b
    · obtain ⟨z,e⟩ := meet ⟨mem_range_self a,h⟩
      obtain ⟨w,hw⟩ := rim z
      change E.b (z,0) = E.b a at e
      rw [← e,← hw]
      exact (D.edge i w).property
    · exact Or.inl (Or.inl h)
  let lift (a : Circle × I) : D.extSet := ⟨E.b a,ext a⟩
  let v := D.caps.q ∘ lift
  have cv : Continuous v := continuous_quotient_mk'.comp (E.b.continuous.subtype_mk _)
  have base (z : Circle) : v (z,0) = D.cap i :=
    (D.cap_fiber i).mpr ⟨_,Subtype.ext (rim z).choose_spec⟩
  have inside (z : Circle) : v (z,1) ∈ Y := by
    exact ⟨⟨⟨fun t => v (z,t),cv.comp (continuous_const.prodMk continuous_id)⟩,base z,rfl⟩⟩
  have off (z : Circle) : (lift (z,1)).val ∉ range D.b := by
    intro h
    obtain ⟨w,hw⟩ := meet ⟨mem_range_self (z,1),h⟩
    exact zero_ne_one (congrArg Prod.snd (E.inj hw))
  let j : Circle → Y := fun z => ⟨v (z,1),inside z⟩
  have cj : Continuous j := (cv.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have ij : Injective j := by
    intro z w e
    have eq : lift (z,1) = lift (w,1) := D.unique_off (congrArg Subtype.val e) (off w)
    exact congrArg Prod.fst (E.inj (congrArg Subtype.val eq))
  have no : p ∉ range j := by
    rintro ⟨z,e⟩
    have eq : D.caps.q (lift (z,1)) = D.cap i := congrArg Subtype.val e
    obtain ⟨w,hw⟩ := (D.cap_fiber i).mp eq
    exact off z ⟨_,congrArg Subtype.val hw⟩
  obtain ⟨k,ki,kb,avoid⟩ := sphere_disk_avoiding s.some cj ij no
  let K : C(UnitDisk,D.caps.Space) := ⟨Subtype.val ∘ k,continuous_subtypeVal.comp k.continuous⟩
  have clear (l : Bool) : D.cap l ∉ range K := by
    rintro ⟨x,hx⟩
    have samePole : l = i := by
      have c : Joined (D.cap i) (D.cap l) := hx ▸ (show Joined (D.cap i) (K x) from (k x).property)
      cases i <;> cases l
      · rfl
      · exact (apart c).elim
      · exact (apart c.symm).elim
      · rfl
    subst l
    exact avoid ⟨x,Subtype.ext hx⟩
  obtain ⟨u,q,uniq⟩ := D.uncap K clear
  have disk : BoundsDisk (E.level 1) := by
    refine ⟨⟨Subtype.val ∘ u,continuous_subtypeVal.comp u.continuous⟩,?_,?_⟩
    · intro x y h
      have eq : u x = u y := Subtype.ext h
      exact ki (Subtype.ext ((q x).symm.trans ((congrArg D.caps.q eq).trans (q y))))
    · ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨z,hz⟩ := kb.subset (mem_image_of_mem k hx)
        exact ⟨z,congrArg Subtype.val (uniq x (lift (z,1)) (congrArg Subtype.val hz))⟩
      · rintro ⟨z,rfl⟩
        obtain ⟨x,hx,e⟩ := kb.symm.subset (mem_range_self z)
        exact ⟨x,hx,congrArg Subtype.val (uniq x (lift (z,1)) (congrArg Subtype.val e.symm)).symm⟩
  obtain ⟨H,start,last,_⟩ := D.to_core i
  have slide := H.level_isotopy
  rw [start,last,← same] at slide
  exact disk.of_isotopic (E.level_isotopy.symm.trans slide)

theorem disk_of_spherical_pole [SimplyConnectedSpace S] (i : Bool)
    (s : Nonempty (↥(pathComponent (D.cap i)) ≃ₜ OnePoint ℂ)) : BoundsDisk (D.level mid) :=
  D.disk_of_spherical_pole_apart i D.poles_of_simplyConnected s

end Cut
end Surface.Epstein
end

open Surface.Epstein
#print axioms sphere_disk_avoiding
#print axioms Cut.disk_of_spherical_pole_apart
#print axioms Cut.disk_of_spherical_pole
