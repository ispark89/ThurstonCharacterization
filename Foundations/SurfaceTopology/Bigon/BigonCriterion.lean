/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.SphereAnnulus
public import Foundations.SurfaceTopology.Intersection.SmallIntersection
public import Foundations.SurfaceTopology.Bigon.BigonCells
public import Foundations.SurfaceTopology.Intersection.CrossingFiniteness

@[expose] public section
open HyperbolicSurface.Representatives Surface.Curves
/-! # Minimal transverse pairs on the marked sphere -/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Bigon
open Pants
variable {P : Set Y} {f g u v : ℝ → Y}

theorem _root_.Surface.Curves.Free.change_curves (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (hu : Simple u) (hv : Simple v)
    (a : CurveIsotopic P (range f) (range u)) (b : CurveIsotopic P (range g) (range v)) :
    Free P u v := by
  have l := of_iso hf hu (h.avoid hf.period) a
  have r := of_iso hg hv ((h.symm hf.period hg.period).avoid hg.period) b
  exact ((l.symm hf.period hu.period).trans h hf.period hg.period).trans r hg.period hv.period

theorem _root_.Surface.Curves.Simple.compact_range (hf : Simple f) : IsCompact (range f) :=
  isCompact_iff_compactSpace.mpr hf.circle.some.symm.compactSpace

/-- The residual case of the bigon criterion. The minimum is taken over
all transverse representatives obtained by changing the first curve. -/
structure ReducedPair (P : Set Y) (u v : ℝ → Y) : Prop where
  first : Simple u
  second : Simple v
  essential : EssentialCurve P (range u)
  free : Free P u v
  cross : CrossesLocally (range u) (range v)
  many : 2 < (range u ∩ range v).ncard
  split : ∃ p ∈ P, ¬ IsPreconnected (side (range u) p ∩ side (range v) p)
  minimal : ∀ E, CurveIsotopic P (range u) E → CrossesLocally E (range v) →
    (range u ∩ range v).ncard ≤ (E ∩ range v).ncard

theorem ReducedPair.no_chart (h : ReducedPair P u v) :
    ¬ Nonempty (BigonChart P (range u) (range v)) := by
  rintro ⟨B⟩
  obtain ⟨E,a,c,e⟩ := B.remove_crossing h.cross
  have m := h.minimal E a c
  have sub : {B.left,B.right} ⊆ range u ∩ range v := by
    rw [← B.crossings]; exact inter_subset_left
  have d := ncard_sdiff_add_ncard_of_subset sub
    (h.cross.finite h.first.compact_range h.second.compact_range)
  rw [ncard_pair B.distinct,← e] at d
  omega

theorem ReducedPair.no_cells (h : ReducedPair P u v) :
    ¬ Nonempty (BigonCells P (range u) (range v)) := fun ⟨F⟩ => h.no_chart F.chart

theorem _root_.Surface.Curves.Free.reduce_transverse (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f))
    (c : CrossesLocally (range f) (range g)) :
    CurveIsotopic P (range f) (range g) ∨
    ∃ u, CurveIsotopic P (range f) (range u) ∧ ReducedPair P u g := by
  classical
  let ok (n : ℕ) := ∃ E, CurveIsotopic P (range f) E ∧ CrossesLocally E (range g) ∧
    (E ∩ range g).ncard = n
  have ex : ∃ n, ok n := ⟨_,_,CurveIsotopic.refl _ _,c,rfl⟩
  obtain ⟨E,a,c',eq⟩ := Nat.find_spec ex
  let e := (a.essential ef).1.some.symm
  let u := walk e
  have hu : Simple u := walk_simple e
  have ru : range u = E := walk_range e
  rw [← ru] at a c' eq
  have hu' := h.change_curves hf hg hu hg a (CurveIsotopic.refl _ _)
  have eu := a.essential ef
  by_cases dis : Disjoint (range u) (range g)
  · exact Or.inl (a.trans (hu'.disjoint_isotopy_via_annulus hu hg fin eu dis))
  by_cases small : (range u ∩ range g).ncard ≤ 2
  · exact Or.inl (a.trans (hu'.isotopic_of_at_most_two hu hg fin eu
      (c'.finite hu.compact_range hg.compact_range) small))
  by_cases s : ∀ p ∈ P, IsPreconnected (side (range u) p ∩ side (range g) p)
  · exact Or.inl (a.trans (hu'.isotopic_of_connected_sides hu hg fin eu s))
  push Not at s
  refine Or.inr ⟨u,a,hu,hg,eu,hu',c',lt_of_not_ge small,s,?_⟩
  intro F b d
  rw [eq]
  exact Nat.find_min' ex ⟨F,a.trans b,d,rfl⟩

end Surface.Bigon
end
