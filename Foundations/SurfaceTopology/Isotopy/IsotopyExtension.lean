/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Representatives.GeodesicCurves

@[expose] public section
open Surface.Curves
/-! # Extending a supported isotopy

The gluing step in a surface ambient-isotopy argument: a continuous
isotopy of a closed region, pointwise fixed on its frontier, extends
by the identity on the ambient surface. This is not a general isotopy
extension theorem for arbitrary embeddings.
-/
open Set Function Surface Thurston Topology
open scoped unitInterval
noncomputable section
namespace Surface.Isotopy
variable {S : Type} [TopologicalSpace S]
  {P A : Set S}

/-- Extend a homeomorphism of a closed subset that is pointwise fixed
on its frontier by the identity. This does not require compactness
of the ambient space. -/
theorem extend_closed_homeomorph {S : Type} [TopologicalSpace S] {A : Set S}
    (cl : IsClosed A) (e : A ≃ₜ A)
    (fix : ∀ x : A, x.val ∈ frontier A → e x = x) :
    ∃ h : S ≃ₜ S, (∀ x : A, h x = (e x).val) ∧ ∀ x ∉ A, h x = x := by
  classical
  let F (e : A ≃ₜ A) (x : S) := if hx : x ∈ A then (e ⟨x,hx⟩).val else x
  have onPart (e : A ≃ₜ A) (x : S) (hx : x ∈ A) : F e x = (e ⟨x,hx⟩).val := by
    simp [F,hx]
  have off (e : A ≃ₜ A) (x : S) (hx : x ∉ A) : F e x = x := by simp [F,hx]
  have cf (f : A ≃ₜ A) (ff : ∀ x : A, x.val ∈ frontier A → f x = x) :
      Continuous (F f) := by
    have hA : ContinuousOn (F f) A := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtypeVal.comp f.continuous).congr (fun x => (onPart f x x.property).symm)
    have hB : ContinuousOn (F f) (closure Aᶜ) := by
      apply continuous_id.continuousOn.congr
      intro x hx
      by_cases m : x ∈ A
      · have hz : x ∈ frontier A := by rw [frontier_eq_closure_inter_closure,cl.closure_eq]; exact ⟨m,hx⟩
        rw [onPart f x m,ff ⟨x,m⟩ hz]
        rfl
      · exact off f x m
    have cover : A ∪ closure Aᶜ = univ := eq_univ_of_forall
      (fun x => by by_cases m : x ∈ A; exact Or.inl m; exact Or.inr (subset_closure m))
    exact continuousOn_univ.mp (cover ▸ hA.union_of_isClosed hB cl isClosed_closure)
  have invfix (x : A) (hx : x.val ∈ frontier A) : e.symm x = x :=
    e.symm_apply_eq.mpr (fix x hx).symm
  have inv (f : A ≃ₜ A) (x : S) : F f.symm (F f x) = x := by
    by_cases hx : x ∈ A
    · rw [onPart f x hx,onPart f.symm _ (f ⟨x,hx⟩).property]
      exact congrArg Subtype.val (f.symm_apply_apply ⟨x,hx⟩)
    · rw [off f x hx,off f.symm x hx]
  let h : S ≃ₜ S :=
    { toEquiv := ⟨F e,F e.symm,inv e,inv e.symm⟩
      continuous_toFun := cf e fix
      continuous_invFun := cf e.symm invfix }
  exact ⟨h,fun x => onPart e x x.property,off e⟩

/-- Extend an isotopy of a closed region to the ambient space,
fixing its complement and all marked points outside the region. -/
theorem extend_supported_isotopy_relative (cl : IsClosed A)
    (H : ContinuousMap (I × A) A) (start : ∀ x : A, H (0,x) = x)
    (homeo : ∀ t : I, IsHomeomorph (fun x : A => H (t,x)))
    (fix : ∀ (t : I) (x : A), x.val ∈ frontier A → H (t,x) = x)
    (marked : ∀ (t : I) (x : A), x.val ∈ P → H (t,x) = x) :
    ∃ u : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap
      u.toContinuousMap P ∧ (∀ x : A, u x = (H (1,x)).val) ∧
      ∀ x ∉ A, u x = x := by
  classical
  let K (z : I × S) : S := if hx : z.2 ∈ A then (H (z.1,⟨z.2,hx⟩)).val else z.2
  have onA (t : I) (x : S) (hx : x ∈ A) : K (t,x) = (H (t,⟨x,hx⟩)).val := by
    simp [K,hx]
  have offA (t : I) (x : S) (hx : x ∉ A) : K (t,x) = x := by simp [K,hx]
  have memA (t : I) (x : S) (hx : x ∈ A) : K (t,x) ∈ A := by
    rw [onA t x hx]
    exact (H (t,⟨x,hx⟩)).property
  have boundary (t : I) (x : S) (hx : x ∈ A) (hy : x ∈ closure Aᶜ) : K (t,x) = x := by
    rw [onA t x hx,fix t ⟨x,hx⟩]
    rw [frontier_eq_closure_inter_closure,cl.closure_eq]
    exact ⟨hx,hy⟩
  let DA : Set (I × S) := Prod.snd ⁻¹' A
  let DB : Set (I × S) := Prod.snd ⁻¹' closure Aᶜ
  have ca : IsClosed DA := cl.preimage continuous_snd
  have cb : IsClosed DB := isClosed_closure.preimage continuous_snd
  have ha : ContinuousOn K DA := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : DA → I × A := fun z => (z.val.1,⟨z.val.2,z.property⟩)
    have cj : Continuous j := continuous_fst.comp continuous_subtypeVal |>.prodMk
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
    have eq : DA.domRestrict K = fun z => (H (j z)).val :=
      funext fun z => onA z.val.1 z.val.2 z.property
    rw [eq]
    exact continuous_subtypeVal.comp (H.continuous.comp cj)
  have hb : ContinuousOn K DB := by
    refine continuous_snd.continuousOn.congr ?_
    rintro ⟨t,x⟩ hx
    by_cases e : x ∈ A
    · exact boundary t x e hx
    · exact offA t x e
  have all : DA ∪ DB = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hx : z.2 ∈ A
    · exact Or.inl hx
    · exact Or.inr (subset_closure hx)
  have cK : Continuous K := continuousOn_univ.mp (all ▸ ha.union_of_isClosed hb ca cb)
  have home (t : I) : IsHomeomorph (fun x : S => K (t,x)) := by
    let e := (homeo t).homeomorph (fun x : A => H (t,x))
    obtain ⟨h,ha,hb⟩ := extend_closed_homeomorph cl e (fix t)
    have eq : (fun x : S => K (t,x)) = h := by
      funext x
      by_cases hx : x ∈ A
      · exact (onA t x hx).trans (ha ⟨x,hx⟩).symm
      · exact (offA t x hx).trans (hb x hx).symm
    rw [eq]
    exact h.isHomeomorph
  let u := (home 1).homeomorph (fun x : S => K (1,x))
  let G : ContinuousMap.HomotopyRel (Homeomorph.refl S).toContinuousMap
      u.toContinuousMap P :=
    { toFun := K
      continuous_toFun := cK
      map_zero_left := by
        intro x
        change K (0,x) = x
        by_cases hx : x ∈ A
        · rw [onA 0 x hx,start]
        · exact offA 0 x hx
      map_one_left := fun _ => rfl
      prop' := by
        intro t x hx
        change K (t,x) = x
        by_cases ha : x ∈ A
        · rw [onA t x ha,marked t ⟨x,ha⟩ hx]
        · exact offA t x ha }
  exact ⟨u,⟨G,home⟩,fun x => onA 1 x x.property,offA 1⟩

/-- The previous extension theorem, when the support avoids all marks. -/
theorem extend_supported_isotopy (cl : IsClosed A) (dis : Disjoint A P)
    (H : ContinuousMap (I × A) A) (start : ∀ x : A, H (0,x) = x)
    (homeo : ∀ t : I, IsHomeomorph (fun x : A => H (t,x)))
    (fix : ∀ (t : I) (x : A), x.val ∈ frontier A → H (t,x) = x) :
    ∃ u : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap
      u.toContinuousMap P ∧ (∀ x : A, u x = (H (1,x)).val) ∧
      ∀ x ∉ A, u x = x :=
  extend_supported_isotopy_relative cl H start homeo fix
    (fun _ x hx => False.elim (disjoint_left.mp dis x.property hx))

end Surface.Isotopy
end
