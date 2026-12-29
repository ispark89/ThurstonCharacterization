/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRelative

@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Bigon
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  [SecondCountableTopology S] [OrientedSurface S]
  {P : Set S} {f g : ℝ → S}

/-- The nonseparating curve can be chosen two-sided. -/
theorem two_sided_nonseparating [ConnectedSpace S] [CompactSpace S]
    (n : ¬ Nonempty (S ≃ₜ OnePoint ℂ)) :
    ∃ T : Set S, Jordan T ∧ Bicollar T ∧ IsConnected Tᶜ := by
  obtain ⟨T,j,c⟩ := nonseparating_of_not_sphere n
  exact ⟨T,j,j.bicollar,c⟩

/-- The annulus in the complement of a closed marked set, with both
boundary images specified. -/
theorem _root_.Surface.Annulus.exact_annulus_rel (cl : IsClosed P) (hf : Simple f) (hg : Simple g)
    (free : Free P f g) (dis : Disjoint (range f) (range g))
    (essential : ¬ BoundsDiskRel P (range g)) :
    (∃ (A : Set S) (e : Circle × I ≃ₜ A), annulusLevel e 0 = range g ∧
      annulusLevel e 1 = range f ∧ Disjoint A P) ∧
      CurveIsotopic P (range f) (range g) := by
  obtain ⟨U,op,_,sub,u,v,hu,hv,hom,rfl,rfl⟩ := free_restriction cl hf hg free
  have off : Disjoint (range u) (range v) := by
    apply disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,h⟩
    exact disjoint_left.mp dis (mem_range_self a) ⟨b,congrArg Subtype.val h⟩
  have ess : ¬ BoundsDisk (range v) := by
    intro d
    apply essential
    rw [range_comp]
    exact d.rel sub
  let := restricted_charts op
  let := restricted_oriented op
  obtain ⟨A,e,l,r⟩ := Surface.Annulus.exact_annulus hu hv hom off ess
  let B := (Subtype.val : U → S) '' A
  let j : Circle × I ≃ₜ B :=
    e.trans (op.isOpenEmbedding_subtypeVal.isEmbedding.homeomorphImage A)
  have eq (t : I) : annulusLevel j t = Subtype.val '' annulusLevel e t := by
    unfold annulusLevel
    rw [← range_comp]
    rfl
  have left : annulusLevel j 0 = range (Subtype.val ∘ v) := by rw [eq,l,range_comp]
  have right : annulusLevel j 1 = range (Subtype.val ∘ u) := by rw [eq,r,range_comp]
  have avoid : Disjoint B P := by
    apply disjoint_left.mpr
    rintro _ ⟨a,_,rfl⟩
    exact sub a.property
  refine ⟨⟨B,j,left,right,avoid⟩,?_⟩
  have iso := surface_annulus_boundary_isotopic_general j cl avoid
  rw [left,right] at iso
  exact iso.symm

end Surface.Epstein
end

