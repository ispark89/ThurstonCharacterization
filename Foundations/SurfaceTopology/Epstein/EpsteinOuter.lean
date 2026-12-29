/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinAtlas

/-!
# Components and outer sides of a cut

A component without a pole would survive as a clopen subset of the
original surface. In a spherical embedding, the two sides of the rims
facing the core intersect only inside the band. An isotopy between the
rims can be chosen to fix any two points outside the band.
-/
@[expose] public section
open Surface.Annulus Surface.Separation
open Set Function Topology Surface Thurston Thurston.Sphere
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.Cut
open Surface.Curves
open Pants
variable {S : Type} [TopologicalSpace S] (D : Cut S)

/-- Every capped component of a connected surface contains a pole. -/
theorem has_pole [T2Space S] [ChartedSpace Plane S] [ConnectedSpace S]
    (x : D.caps.Space) : ∃ i, D.cap i ∈ pathComponent x := by
  by_contra! avoid
  let U := D.caps.q ⁻¹' pathComponent x
  let A := (Subtype.val : D.extSet → S) '' U
  have co : IsClopen U := (D.clopen_component x).preimage continuous_quotient_mk'
  have away : Disjoint A (range D.b) := by
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨⟨z,t⟩,e⟩
    have b : D.b (z,t) ∈ D.extSet := e.symm ▸ y.property
    change D.caps.q y ∈ pathComponent x at hy
    rcases (D.at_end z t).mp b with rfl|rfl
    · rw [show y = D.edge false z from Subtype.ext e.symm,D.cap_eq] at hy
      exact avoid false hy
    · rw [show y = D.edge true z from Subtype.ext e.symm,D.cap_eq] at hy
      exact avoid true hy
  have cf : Aᶜ = (Subtype.val : D.extSet → S) '' Uᶜ ∪ range D.b := by
    ext y
    constructor
    · intro hy
      by_cases h : y ∈ range D.b
      · exact Or.inr h
      · exact Or.inl ⟨⟨y,Or.inl (Or.inl h)⟩,fun e => hy ⟨_,e,rfl⟩,rfl⟩
    · rintro (⟨z,hz,rfl⟩|h)
      · rintro ⟨w,hw,e⟩
        exact hz ((show w = z from Subtype.ext e) ▸ hw)
      · exact fun m => disjoint_left.mp away m h
  have ao : IsClopen A := by
    refine ⟨D.closed_ext.isClosedMap_subtypeVal U co.isClosed,isClosed_compl_iff.mp ?_⟩
    rw [cf]
    exact (D.closed_ext.isClosedMap_subtypeVal _ co.isOpen.isClosed_compl).union
      (isCompact_range D.b.continuous).isClosed
  obtain ⟨z,ez⟩ := Quotient.exists_rep x
  have m : z ∈ U := by
    change D.caps.q z ∈ pathComponent x
    rw [show D.caps.q z = x from ez]
    exact mem_pathComponent_self x
  have eq := ao.eq_univ ⟨_,z,m,rfl⟩
  exact disjoint_left.mp away (eq.symm.subset (mem_univ _)) (mem_range_self (1,mid))

theorem band_side {j : S → Y} (cj : Continuous j) (ij : Injective j) (i : Bool)
    {x : S} (hx : x ∈ range D.b) (hn : x ∉ D.level (if i then 1 else 0)) :
    j x ∈ side (j '' D.level (if i then 1 else 0)) (j (D.b (1,mid))) := by
  let t : I := if i then 1 else 0
  have pr : IsPreconnected ({t}ᶜ : Set I) := by
    cases i
    · rw [show ({t}ᶜ : Set I) = Ioi 0 from Set.ext fun u => by
        change u ≠ 0 ↔ 0 < u
        exact ⟨fun h => lt_of_le_of_ne (unitInterval.nonneg u) h.symm,fun h => h.ne'⟩]
      exact isPreconnected_Ioi
    · rw [show ({t}ᶜ : Set I) = Iio 1 from Set.ext fun u => by
        change u ≠ 1 ↔ u < 1
        exact ⟨fun h => lt_of_le_of_ne (unitInterval.le_one u) h,fun h => h.ne⟩]
      exact isPreconnected_Iio
  let H := (j ∘ D.b) '' (univ ×ˢ ({t}ᶜ : Set I))
  have linked : IsPreconnected H :=
    (isPreconnected_univ.prod pr).image _ (cj.comp D.b.continuous).continuousOn
  have away : H ⊆ (j '' D.level t)ᶜ := by
    rintro _ ⟨⟨z,s⟩,hs,rfl⟩ ⟨_,⟨w,rfl⟩,e⟩
    exact hs.2 (congrArg Prod.snd (D.inj (ij e)).symm)
  have m : j (D.b (1,mid)) ∈ H := by
    refine ⟨(1,mid),⟨trivial,fun e => ?_⟩,rfl⟩
    have h := congrArg Subtype.val (show mid = t from e)
    cases i <;> norm_num [mid,t] at h
  obtain ⟨⟨z,s⟩,rfl⟩ := hx
  exact linked.subset_connectedComponentIn m away ⟨(z,s),⟨trivial,fun h => hn
    ⟨z,congrArg D.b (Prod.ext rfl (show s = t from h).symm)⟩⟩,rfl⟩

/-- A point outside the band lies on the far side of at least one rim. -/
theorem outside_side {j : S → Y} (cj : Continuous j) (ij : Injective j)
    {x : S} (hx : x ∉ range D.b) :
    ∃ i : Bool, j x ∉ side (j '' D.level (if i then 1 else 0)) (j (D.b (1,mid))) := by
  by_contra! no
  let c := j (D.b (1,mid))
  let C := j '' D.level 0
  let F := j '' D.level 1
  let b := j ∘ D.b
  have cb : Continuous b := cj.comp D.b.continuous
  have ib : Injective b := ij.comp D.inj
  have rg (t) : range (fun z : Circle => b (z,t)) = j '' D.level t :=
    range_comp j (fun z => D.b (z,t))
  have hc : Nonempty (C ≃ₜ Circle) := by
    unfold C; rw [← rg]
    have cf := cb.comp (continuous_id.prodMk (continuous_const (y:=(0:I))))
    have ji : Injective (fun z : Circle => b (z,0)) := fun _ _ h => congrArg Prod.fst (ib h)
    exact ⟨(cf.isClosedEmbedding ji).isEmbedding.toHomeomorph.symm⟩
  have other : ∃ p ∈ Cᶜ, p ∉ side C c := by
    obtain ⟨a,ha,d,hd,h⟩ := separation_of_sphere (Homeomorph.refl Y) ∅ C hc (disjoint_empty C)
    by_contra! m
    apply h
    rw [← connectedComponentIn_eq (m a ha)]
    exact m d hd
  obtain ⟨p,hp,out⟩ := other
  have dis : Disjoint C F := by
    unfold C F; rw [← rg,← rg]
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,e⟩
    exact one_ne_zero (congrArg Prod.snd (ib e))
  have far : Disjoint (side C p) (range b) := by
    apply disjoint_left.mpr
    rintro _ h ⟨a,rfl⟩
    have safe : D.b a ∉ D.level 0 := fun m => side_sub p C h (mem_image_of_mem j m)
    have m : b a ∈ side C c := D.band_side cj ij false (mem_range_self a) safe
    exact out ((same h m) ▸ mem_connectedComponentIn hp)
  have avoid : Disjoint (side C p) F := far.mono_right (by
    unfold F; rw [← rg]; rintro _ ⟨z,rfl⟩; exact ⟨_,rfl⟩)
  have inc := (outside_of_circle hc dis hp avoid).2
  have first : b (1,0) ∈ C := mem_image_of_mem j (show D.b (1,0) ∈ D.level 0 from ⟨1,rfl⟩)
  have cside : b (1,0) ∈ side F c := D.band_side cj ij true (mem_range_self (1,0))
    (fun h => disjoint_left.mp dis first (mem_image_of_mem j h))
  have right : j x ∈ side F p := by
    rw [same (inc first) cside]
    exact no true
  have clear : Disjoint (range b) {p,j x} := by
    apply disjoint_right.mpr
    rintro _ (rfl|h)
    · exact disjoint_left.mp far (mem_connectedComponentIn hp)
    · rintro ⟨a,ha⟩
      exact hx ⟨a,ij (ha.trans h)⟩
  let a := (cb.isClosedEmbedding ib).isEmbedding.toHomeomorph
  obtain ⟨d,⟨H,_⟩,eq⟩ := annulus_ends_of_rounding round_sphere_circle (Homeomorph.refl Y)
    a (Set.Finite.isClosed (by simp : ({p,j x} : Set Y).Finite)) clear
  have eq' : d '' C = F := by
    unfold C F; rw [← rg,← rg]; exact eq
  have fix (y : Y) (hy : y ∈ ({p,j x} : Set Y)) : d.symm y = y := by
    apply d.symm_apply_eq.mpr
    exact (H.eq_fst (t:=1) hy).symm.trans (H.apply_one y)
  have back : j x ∈ side C p := by
    have m := d.symm.continuous.continuousOn.image_connectedComponentIn_subset
      (show p ∈ Fᶜ from disjoint_left.mp avoid (mem_connectedComponentIn hp))
      (mem_image_of_mem d.symm right)
    rw [fix _ (by simp),fix _ (by simp),d.symm.image_compl,← eq',show d.symm '' (d '' C) = C from d.toEquiv.symm_image_image C] at m
    exact m
  exact out ((same back (show j x ∈ side C c from no false)) ▸ mem_connectedComponentIn hp)

end Surface.Epstein.Cut
end
open Surface.Epstein
#print axioms Cut.has_pole
#print axioms Cut.band_side
#print axioms Cut.outside_side
