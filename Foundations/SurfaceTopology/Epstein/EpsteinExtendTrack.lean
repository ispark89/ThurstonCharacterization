/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Curves.SimpleCurves

/-! # Extending a compactly supported isotopy from an open subspace

The support is compact *in the open set*. Its image in the Hausdorff ambient
space is closed, so the isotopy and the identity agree on an open overlap.
No compactness or manifold structure on the ambient space is required. -/
@[expose] public section
open Set Function Topology Surface Thurston
noncomputable section
namespace Surface.Curves
end Surface.Curves
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {A B C D U V W K : Set S}

open scoped unitInterval

variable [T2Space S] {K' : Set U}

private def extendTrack {T : Type} (F : T × U → U) (z : T × S) : S := by
  classical
  exact if hx : z.2 ∈ U then (F (z.1,⟨z.2,hx⟩)).val else z.2

omit [TopologicalSpace S] [T2Space S] in
private theorem extendTrack_in {T : Type} (F : T × U → U) (t : T) (x : U) :
    extendTrack F (t,x.val) = (F (t,x)).val := by
  simp [extendTrack,x.property]

omit [TopologicalSpace S] [T2Space S] in
private theorem extendTrack_out {T : Type} (F : T × U → U) (t : T) {x : S} (hx : x ∉ U) :
    extendTrack F (t,x) = x := by
  simp [extendTrack,hx]

private theorem continuous_extendTrack {T : Type} [TopologicalSpace T]
    (op : IsOpen U) (compact : IsCompact K') {F : T × U → U} (cf : Continuous F)
    (fix : ∀ (t : T) (x : U), x ∉ K' → F (t,x) = x) : Continuous (extendTrack F) := by
  let L := (Subtype.val : U → S) '' K'
  let D : Set (T × S) := Prod.snd ⁻¹' U
  let E : Set (T × S) := Prod.snd ⁻¹' Lᶜ
  have od : IsOpen D := op.preimage continuous_snd
  have oe : IsOpen E :=
    (compact.image continuous_subtypeVal).isClosed.isOpen_compl.preimage continuous_snd
  have cd : ContinuousOn (extendTrack F) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : D → T × U := fun z => (z.val.1,⟨z.val.2,z.property⟩)
    have cj : Continuous j := (continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
    exact (continuous_subtypeVal.comp (cf.comp cj)).congr
      (fun z => (extendTrack_in F z.val.1 (j z).2).symm)
  have ce : ContinuousOn (extendTrack F) E := by
    apply continuous_snd.continuousOn.congr
    rintro ⟨t,x⟩ hx
    by_cases m : x ∈ U
    · have h : (⟨x,m⟩ : U) ∉ K' := fun k => hx ⟨⟨x,m⟩,k,rfl⟩
      exact (extendTrack_in F t ⟨x,m⟩).trans (congrArg Subtype.val (fix t _ h))
    · exact extendTrack_out F t m
  have all : D ∪ E = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases m : z.2 ∈ U
    · exact Or.inl m
    · right
      rintro ⟨y,_,e⟩
      exact m (e ▸ y.property)
  exact continuousOn_univ.mp (all ▸ cd.union_of_isOpen ce od oe)

/-- Extend an ambient isotopy supported in a compact subset of an open set.
The extension realizes the same final homeomorphism there and fixes the
entire complement throughout. -/
theorem extend_open_isotopy (op : IsOpen U) (compact : IsCompact K')
    {h : U ≃ₜ U} (iso : SurfaceIsotopicRel (Homeomorph.refl U).toContinuousMap
      h.toContinuousMap K'ᶜ) :
    ∃ g : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap
      g.toContinuousMap (Subtype.val '' K')ᶜ ∧ ∀ x : U, g x.val = (h x).val := by
  obtain ⟨H,hh⟩ := iso
  have cf : Continuous (extendTrack H) :=
    continuous_extendTrack op compact H.continuous fun t _ hx => H.eq_fst t hx
  have home (t : I) : IsHomeomorph (fun x : S => extendTrack H (t,x)) := by
    let e := (hh t).homeomorph (fun x => H (t,x))
    let J : I × U → U := fun z => e.symm z.2
    have cj : Continuous (extendTrack J) :=
      continuous_extendTrack op compact (e.symm.continuous.comp continuous_snd) fun _ x hx =>
        e.symm_apply_eq.mpr (show e x = x from H.eq_fst t hx).symm
    let d : S ≃ₜ S :=
      { toFun := fun x => extendTrack H (t,x)
        invFun := fun x => extendTrack J (t,x)
        left_inv := by
          intro x
          by_cases m : x ∈ U
          · let y : U := ⟨x,m⟩
            exact (congrArg (fun a => extendTrack J (t,a)) (extendTrack_in H t y)).trans
              ((extendTrack_in J t (e y)).trans (congrArg Subtype.val (e.symm_apply_apply y)))
          · exact (congrArg (fun a => extendTrack J (t,a)) (extendTrack_out H t m)).trans
              (extendTrack_out J t m)
        right_inv := by
          intro x
          by_cases m : x ∈ U
          · let y : U := ⟨x,m⟩
            exact (congrArg (fun a => extendTrack H (t,a)) (extendTrack_in J t y)).trans
              ((extendTrack_in H t (e.symm y)).trans (congrArg Subtype.val (e.apply_symm_apply y)))
          · exact (congrArg (fun a => extendTrack H (t,a)) (extendTrack_out J t m)).trans
              (extendTrack_out H t m)
        continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
        continuous_invFun := cj.comp (continuous_const.prodMk continuous_id) }
    exact d.isHomeomorph
  let g := (home 1).homeomorph (fun x : S => extendTrack H (1,x))
  let G : ContinuousMap.HomotopyRel (Homeomorph.refl S).toContinuousMap
      g.toContinuousMap (Subtype.val '' K')ᶜ :=
    { toFun := extendTrack H
      continuous_toFun := cf
      map_zero_left := by
        intro x
        by_cases m : x ∈ U
        · exact (extendTrack_in H 0 ⟨x,m⟩).trans (congrArg Subtype.val (H.apply_zero _))
        · exact extendTrack_out H 0 m
      map_one_left := fun _ => rfl
      prop' := by
        intro t x hx
        by_cases m : x ∈ U
        · let y : U := ⟨x,m⟩
          have out : y ∉ K' := fun h => hx (mem_image_of_mem _ h)
          exact (extendTrack_in H t y).trans (congrArg Subtype.val (H.eq_fst t out))
        · exact extendTrack_out H t m }
  exact ⟨g,⟨G,home⟩,fun x => (extendTrack_in H 1 x).trans (congrArg Subtype.val (H.apply_one x))⟩

/-- The extended track retains the same compact support bound. -/
theorem extend_curve_supported (op : IsOpen U) (compact : IsCompact K')
    {E F : Set U} (iso : CurveIsotopic K'ᶜ E F) :
    CurveIsotopic (Subtype.val '' K')ᶜ (Subtype.val '' E) (Subtype.val '' F) := by
  obtain ⟨h,ih,rfl⟩ := iso
  obtain ⟨g,i,eq⟩ := extend_open_isotopy op compact ih
  refine ⟨g,i,?_⟩
  rw [← image_comp, ← image_comp]
  exact image_congr fun x _ => eq x

/-- Relative ambient isotopy of the images of two subsets. -/
theorem extend_curve_isotopy {P : Set S} (op : IsOpen U) (sub : U ⊆ Pᶜ)
    (compact : IsCompact K') {E F : Set U} (iso : CurveIsotopic K'ᶜ E F) :
    CurveIsotopic P (Subtype.val '' E) (Subtype.val '' F) := by
  obtain ⟨g,i,e⟩ := extend_curve_supported op compact iso
  refine ⟨g,i.mono ?_,e⟩
  rintro _ hx ⟨y,_,rfl⟩
  exact sub y.property hx

end Surface.Epstein
end

#print axioms Surface.Epstein.extend_curve_isotopy
