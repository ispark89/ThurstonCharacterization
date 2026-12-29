/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinComponents
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section
/-! # A sphere with at most two omitted points

Place one omitted point at infinity and translate any remaining omission
to zero. The complex exponential is then an explicit universal covering.
-/
open Set Function Topology Thurston.Sphere
open scoped OnePoint
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {X : Type} [TopologicalSpace X]

theorem model_one_planar_omission {f : X → ℂ} (hf : IsOpenEmbedding f)
    (one : (range f)ᶜ.Subsingleton) : Cut.PlaneOrSphere X := by
  by_cases all : range f = univ
  · let e := ((hf.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr all)).trans (Homeomorph.Set.univ ℂ)).symm
    have cov : IsCoveringMap (id : ℂ → ℂ) := by
      apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
      exact (Homeomorph.refl ℂ).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
        (fun x _ => finite_singleton x) (Homeomorph.refl ℂ).isLocalHomeomorph.isLocalHomeomorphOn
    exact Or.inl ⟨_,cov.homeomorph_comp e,e.surjective⟩
  obtain ⟨a,ha⟩ := nonempty_compl.mpr all
  let T := Homeomorph.addRight (-a)
  have h : range (T ∘ f) = {z : ℂ | z ≠ 0} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      change f x + -a ≠ 0
      rw [← sub_eq_add_neg]
      exact sub_ne_zero.mpr (fun e => ha ⟨x,e⟩)
    · intro hz
      have mem : z + a ∈ range f := by
        by_contra hn
        have e : z + a = a := one hn ha
        exact hz (add_right_cancel (e.trans (zero_add a).symm))
      obtain ⟨x,hx⟩ := mem
      exact ⟨x,show f x + -a = z by rw [hx]; simp⟩
  let e := ((T.isOpenEmbedding.comp hf).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr h)).symm
  refine Or.inl ⟨_,Complex.isCoveringMap_exp.homeomorph_comp e,e.surjective.comp ?_⟩
  intro z
  exact ⟨Complex.log z.val,Subtype.ext (Complex.exp_log z.property)⟩

theorem model_few_omissions {j : X → OnePoint ℂ} (hj : IsOpenEmbedding j)
    (few : ∃ p q, (range j)ᶜ ⊆ {p,q}) : Cut.PlaneOrSphere X := by
  by_cases all : range j = univ
  · exact Or.inr ⟨(hj.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr all)).trans (Homeomorph.Set.univ _)⟩
  obtain ⟨a,ha⟩ := nonempty_compl.mpr all
  obtain ⟨T,_,Ta⟩ := send_to_infty a
  have fin (x : X) : T (j x) ≠ ∞ := fun h => ha ⟨x,T.injective (h.trans Ta.symm)⟩
  choose f hf using fun x => OnePoint.ne_infty_iff_exists.mp (fin x)
  have ef : IsOpenEmbedding f :=
    OnePoint.isOpenEmbedding_coe.of_comp f (by
      rw [show OnePoint.some ∘ f = T ∘ j from funext hf]
      exact T.isOpenEmbedding.comp hj)
  apply model_one_planar_omission ef
  obtain ⟨p,q,b⟩ := few
  have miss (z : ℂ) (h : z ∈ (range f)ᶜ) :
      (z : Y) = T p ∨ (z : Y) = T q := by
    have n : T.symm (z : Y) ∈ (range j)ᶜ := by
      rintro ⟨x,e⟩
      apply h
      exact ⟨x,OnePoint.coe_injective ((hf x).trans (by rw [e,T.apply_symm_apply]))⟩
    rcases b n with l | r
    · exact Or.inl ((T.apply_symm_apply _).symm.trans (congrArg T l))
    · exact Or.inr ((T.apply_symm_apply _).symm.trans (congrArg T r))
  intro u hu v hv
  apply OnePoint.coe_injective
  rcases b ha with l | r
  · have e : T p = ∞ := (congrArg T (Eq.symm l)).trans Ta
    exact ((miss _ hu).resolve_left (fun h => OnePoint.coe_ne_infty _ (h.trans e))).trans
      ((miss _ hv).resolve_left (fun h => OnePoint.coe_ne_infty _ (h.trans e))).symm
  · have e : T q = ∞ := (congrArg T (Eq.symm r)).trans Ta
    exact ((miss _ hu).resolve_right (fun h => OnePoint.coe_ne_infty _ (h.trans e))).trans
      ((miss _ hv).resolve_right (fun h => OnePoint.coe_ne_infty _ (h.trans e))).symm

end Surface.Epstein
end
open Surface.Epstein
#print axioms model_one_planar_omission
#print axioms model_few_omissions
