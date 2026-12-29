/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRatio
@[expose] public section
open Surface.Annulus Surface.Disk
/-! Read the interior of a closed collar as a plane chart and choose the orientation by conjugating if necessary. -/
open Set Function Filter Topology Surface Thurston Metric
open scoped unitInterval ComplexConjugate
noncomputable section
namespace Surface.Epstein.Transport
open Surface.Curves
open Surface.Orientation
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
def ringMap (a : Circle × I) := (radialBandHomeomorph a).val
theorem ring_norm (a : Circle × I) : ‖ringMap a‖ = 1+a.2.val := by
  rw [ringMap,radialBandHomeomorph_val,norm_smul,Real.norm_of_nonneg
    (by linarith [a.2.property.1] : 0 ≤ 1+a.2.val),Circle.norm_coe,mul_one]

theorem collar_frame (D : Cut S) :
    ∃ c : OpenPartialHomeomorph S ℂ, c.source ⊆ range D.b ∧
      ∀ a : Circle × I, 0 < a.2.val → a.2.val < 1 →
        D.b a ∈ c.source ∧ c (D.b a) = ringMap a := by
  let W := {a : Circle × I | 0 < a.2.val ∧ a.2.val < 1}
  let r : C(Circle × I,ℂ) := ⟨ringMap,continuous_subtypeVal.comp radialBandHomeomorph.continuous⟩
  have ir : Injective r := Subtype.val_injective.comp radialBandHomeomorph.injective
  obtain ⟨cd,ld⟩ := inverse_on_unique D.b W (fun _ _ _ h => D.inj h)
  obtain ⟨cr,lr⟩ := inverse_on_unique r W (fun _ _ _ h => ir h)
  have so : IsOpen (D.b '' W) := by
    have eq : D.b '' W = interior (range D.b) \ (D.level 0 ∪ D.level 1) := by
      ext x
      constructor
      · rintro ⟨⟨z,t⟩,⟨a,b⟩,rfl⟩
        refine ⟨surface_annulus_inner (D.b.continuous.isClosedEmbedding D.inj).isEmbedding.toHomeomorph z t a b,?_⟩
        rintro (⟨w,h⟩|⟨w,h⟩)
        · have e : (w,(0:I)) = (z,t) := D.inj h
          exact a.ne (congrArg Subtype.val (Prod.mk.inj e).2)
        · have e : (w,(1:I)) = (z,t) := D.inj h
          exact b.ne (congrArg Subtype.val (Prod.mk.inj e).2.symm)
      · rintro ⟨m,n⟩
        obtain ⟨⟨z,t⟩,rfl⟩ := interior_subset m
        refine ⟨(z,t),⟨lt_of_le_of_ne t.property.1 ?_,lt_of_le_of_ne t.property.2 ?_⟩,rfl⟩
        · intro e
          have h : t = 0 := Subtype.ext e.symm
          subst t; exact n (Or.inl ⟨z,rfl⟩)
        · intro e
          have h : t = 1 := Subtype.ext e
          subst t; exact n (Or.inr ⟨z,rfl⟩)
    rw [eq]; exact isOpen_interior.sdiff ((D.closed_level _).union (D.closed_level _))
  have to' : IsOpen (r '' W) := by
    have eq : r '' W = {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} := by
      ext x
      constructor
      · rintro ⟨a,⟨l,h⟩,rfl⟩
        change 1 < ‖ringMap a‖ ∧ ‖ringMap a‖ < 2
        rw [ring_norm]; constructor <;> linarith
      · rintro ⟨l,h⟩
        obtain ⟨a,e⟩ := radialBandHomeomorph.surjective (⟨x,l.le,h.le⟩ : RadialBand)
        have m : ringMap a = x := congrArg Subtype.val e
        rw [← m,ring_norm] at l h
        exact ⟨a,⟨by linarith,by linarith⟩,m⟩
    rw [eq]; exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let c : OpenPartialHomeomorph S ℂ :=
    { toFun := r ∘ invFun D.b
      invFun := D.b ∘ invFun r
      source := D.b '' W
      target := r '' W
      map_source' := by rintro _ ⟨a,h,rfl⟩; exact ⟨a,h,congrArg r (ld h).symm⟩
      map_target' := by rintro _ ⟨a,h,rfl⟩; exact ⟨a,h,congrArg D.b (lr h).symm⟩
      left_inv' := by rintro _ ⟨a,h,rfl⟩; simp only [comp_apply,ld h,lr h]
      right_inv' := by rintro _ ⟨a,h,rfl⟩; simp only [comp_apply,lr h,ld h]
      continuousOn_toFun := r.continuous.comp_continuousOn cd
      continuousOn_invFun := D.b.continuous.comp_continuousOn cr
      open_source := so
      open_target := to' }
  exact ⟨c,image_subset_range _ _,fun a l h => ⟨⟨a,⟨l,h⟩,rfl⟩,congrArg r (ld (show a ∈ W from ⟨l,h⟩))⟩⟩

variable [SecondCountableTopology S] [OrientedSurface S]
theorem orient_frame (c : OpenPartialHomeomorph S ℂ) (x : S) (h : x ∈ c.source) :
    ∃ d : OpenPartialHomeomorph S ℂ, d.source = c.source ∧ test d x ∧
      ((∀ y, d y = c y) ∨ (∀ y, d y = conj (c y))) := by
  let b := c.transHomeomorph (Homeomorph.addRight (-(c x)))
  have hx : x ∈ b.source := h
  have hz : b x = 0 := add_neg_cancel _
  rcases either b x hx hz with a|a
  · refine ⟨c,rfl,?_,Or.inl (fun _ => rfl)⟩
    obtain ⟨L,l⟩ := a
    refine ⟨L,?_⟩
    filter_upwards [l] with y hy
    refine ⟨hy.1,?_⟩
    rw [← hy.2]
    exact (add_sub_add_right_eq_sub (c y) (c x) (-(c x))).symm
  · let d := c.transHomeomorph Complex.conjCLE.toHomeomorph
    refine ⟨d,rfl,?_,Or.inr (fun _ => rfl)⟩
    obtain ⟨L,l⟩ := a
    refine ⟨L,?_⟩
    filter_upwards [l] with y hy
    refine ⟨hy.1,?_⟩
    rw [← hy.2]
    change conj (c y) - conj (c x) = conj (c y + -c x) - conj (c x + -c x)
    rw [map_add,map_add,add_sub_add_right_eq_sub]
end Surface.Epstein.Transport
end
#print axioms Surface.Epstein.Transport.orient_frame
