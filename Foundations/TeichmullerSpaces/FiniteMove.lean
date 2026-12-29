/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Pants.Sides

@[expose] public section
/-! # Positive homeomorphisms matching prescribed finite positions

A point in the complement of finitely many marks has a connected
neighborhood disjoint from the marks and missing an open set. Moving
the point inside this neighborhood gives a positive map since its germ
on the omitted open set is the identity. Connectedness and induction
extend these moves to arbitrary pairs of ordered configurations. -/

open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Thurston.Sphere OnePoint Manifold
noncomputable section
namespace Surface

namespace Position
local instance : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace ℂ Y

theorem positive_of_fixed (e : Y ≃ₜ Y) (z : ℂ) (fix : ∀ᶠ w in 𝓝 (z : Y), e w = w) :
    Positive e := by
  let a := Quadratic.shift (-z)
  have p : PositiveMarking a := Quadratic.positive_shift _
  have top : a z = ((0:ℂ) : Y) := congrArg OnePoint.some (add_neg_cancel z)
  have ha : Orientation.test (south ∘ a) (z:Y) := by
    have mem : a z ∈ south.source := by rw [south_source,top]; exact OnePoint.coe_ne_infty _
    exact (orientedChart_iff _).mp p _ (chart_mem_atlas Plane (z:Y)) _ (mem_chart_source _ _)
      ⟨trivial,mem⟩
  have pos : PositiveMarking (e.trans a) := by
    apply Orientation.propagate _ (z:Y)
    · rw [Homeomorph.trans_apply,fix.self_of_nhds,top]
    · refine SameOrientation.congr ha .rfl ?_
      filter_upwards [fix] with t ht
      simp [ht]
  have eq : (e.trans a).trans a.symm = e := by ext t; exact a.symm_apply_apply _
  rw [← eq]
  exact (Positive.of_marking pos).trans (Positive.of_marking p).symm

theorem move_avoiding {K : Set Y} (fin : K.Finite) {x y : Y} (hx : x ∉ K) (hy : y ∉ K) :
    ∃ e : Y ≃ₜ Y, Positive e ∧ (∀ z ∈ K, e z = z) ∧ e x = y := by
  let R (u v : Y) := ∃ e : Y ≃ₜ Y, Positive e ∧ (∀ z ∈ K, e z = z) ∧ e u = v
  have conn : IsPreconnected (univ \ K) :=
    Pants.minus_finite isOpen_univ isPreconnected_univ fin
  refine conn.induction₂ R ?_ ?_ ?_ ⟨trivial,hx⟩ ⟨trivial,hy⟩
  · intro u hu
    obtain ⟨z,hz⟩ : ∃ z : ℂ, u ≠ (z:Y) := by
      by_cases e : u = ((0:ℂ):Y)
      · exact ⟨1,fun h => zero_ne_one (OnePoint.coe_injective (e.symm.trans h))⟩
      · exact ⟨0,e⟩
    obtain ⟨U,V,op,op',mu,mv,dis⟩ := t2_separation hz
    let W := connectedComponentIn (U \ K) u
    have m : u ∈ W := mem_connectedComponentIn ⟨mu,hu.2⟩
    have ow : IsOpen W := (op.sdiff fin.isClosed).connectedComponentIn
    have sub : W ⊆ U \ K := connectedComponentIn_subset _ _
    have miss (v) (h : v ∈ V) : v ∉ W := fun e => disjoint_left.mp dis (sub e).1 h
    filter_upwards [nhdsWithin_le_nhds (ow.mem_nhds m)] with v hv
    obtain ⟨e,fixed,h⟩ := Pants.move ow isPreconnected_connectedComponentIn m hv (miss _ mv)
    refine ⟨e,positive_of_fixed _ z ?_,fun k mk => fixed _ (fun a => (sub a).2 mk),h⟩
    filter_upwards [op'.mem_nhds mv] with w hw using fixed _ (miss _ hw)
  · rintro u v w _ _ _ ⟨e,p,fix,rfl⟩ ⟨e',p',fix',rfl⟩
    exact ⟨e.trans e',p.trans p',fun k hk => by rw [Homeomorph.trans_apply,fix _ hk,fix' _ hk],rfl⟩
  · rintro u v _ _ ⟨e,p,fix,rfl⟩
    exact ⟨e.symm,p.symm,fun k hk => e.symm_apply_eq.mpr (fix _ hk).symm,e.symm_apply_apply _⟩

end Position

/-- Every matching of two labelled finite subsets is realized by a
positive homeomorphism of the sphere. -/
theorem positive_matching {ι : Type} [Finite ι] (u v : ι → Y)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ h : Y ≃ₜ Y, PositiveMarking h ∧ ∀ i, h (u i) = v i := by
  have step (s : Set ι) (fin : s.Finite) :
      ∃ h : Y ≃ₜ Y, Positive h ∧ ∀ i ∈ s, h (u i) = v i := by
    induction s,fin using Set.Finite.induction_on with
    | empty => exact ⟨Homeomorph.refl _, Positive.of_marking positiveId,by simp⟩
    | @insert i s hi fs ih =>
      obtain ⟨e,p,good⟩ := ih
      have fresh : e (u i) ∉ v '' s := by
        rintro ⟨j,hj,eq⟩
        exact hi (hu (e.injective ((good _ hj).trans eq)) ▸ hj)
      obtain ⟨g,pg,fix,eq⟩ := Position.move_avoiding (fs.image v) fresh
        (mt hv.mem_set_image.mp hi)
      refine ⟨e.trans g,p.trans pg,?_⟩
      rintro j (rfl|hj)
      · exact eq
      · rw [Homeomorph.trans_apply,good _ hj,fix _ (mem_image_of_mem _ hj)]
  obtain ⟨e,p,h⟩ := step univ finite_univ
  exact ⟨e,p.marking,fun i => h _ trivial⟩

/-- A positive marking placing all labels at the given positions. -/
theorem marked_positions {S : Type} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
    (sphere : Nonempty (S ≃ₜ OnePoint ℂ)) (fin : P.Finite) (t : P → Y)
    (inj : Function.Injective t) : ∃ m : S ≃ₜ Y, PositiveMarking m ∧ ∀ p : P, m p = t p := by
  obtain ⟨m,p⟩ := External.positive_marking inferInstance sphere
  let := fin.fintype
  obtain ⟨e,pe,eq⟩ := positive_matching (fun x : P => m x) t
    (m.injective.comp Subtype.val_injective) inj
  exact ⟨m.trans e,((Positive.of_marking p).trans (Positive.of_marking pe)).marking,eq⟩

end Surface
end
