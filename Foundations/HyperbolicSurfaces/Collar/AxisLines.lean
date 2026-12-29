/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Representatives.AxisStraightening

@[expose] public section
/-! # The lifted lines of a simple geodesic

Take inverse images of the real diameter under deck transformations.
They are connected and two meeting lines coincide, since a deck map
taking one diameter point to another acts by translation on that axis.
-/
open Set Function Filter Topology Complex
open scoped Manifold ContDiff
noncomputable section
namespace Surface.Collar.Holonomy
open Bands Polar

/-- A lifted axis, indexed by a deck map back to the real diameter. -/
abbrev axisLine (m : U) : Set disk := {z : disk | (m.act z).im = 0}

theorem axisLine_iff {m : U} (v : m.valid) {z : disk} :
    z ∈ axisLine m ↔ ∃ t : ℝ, m.act z = (Real.tanh t : ℂ) := by
  constructor
  · intro hit
    change (m.act z).im = 0 at hit
    exact Y_zero (U.maps v z.property) (by simp [Bands.Y,hit])
  · rintro ⟨t,eq⟩
    change (m.act z).im = 0
    rw [eq,ofReal_im]

/-- Each inverse diameter is the continuous image of the real line. -/
theorem axisLine_preconnected {m : U} (v : m.valid) : IsPreconnected (axisLine m) := by
  let w : ℝ → disk := fun s =>
    ⟨m⁻¹.act (Real.tanh s : ℂ),U.maps (U.inv_valid v) (tanh_inside _)⟩
  have ct : Continuous Real.tanh := by
    change Continuous (fun s : ℝ => Real.tanh s)
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun s => (Real.cosh_pos s).ne')
  have cw : Continuous w :=
    ((Deck.hol (U.inv_valid v)).continuousOn.comp_continuous (continuous_ofReal.comp ct)
      (fun s => tanh_inside s)).subtype_mk _
  have eq : axisLine m = range w := by
    ext z
    rw [axisLine_iff v]
    constructor
    · rintro ⟨s,hs⟩
      refine ⟨s,Subtype.ext ?_⟩
      change m⁻¹.act (Real.tanh s : ℂ) = z.val
      rw [← hs,act_inv v z.property]
    · rintro ⟨s,rfl⟩
      exact ⟨s,inv_act v (tanh_inside _)⟩
  rw [eq]
  exact isPreconnected_range cw

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {C : Cover X} {g : ClosedGeodesic C} {p : ℂ → X}

private theorem line_inclusion (a : AxisCover g p) {m n : U}
    (hm : Deck p m) (hn : Deck p n) {z : disk} (mz : z ∈ axisLine m) (nz : z ∈ axisLine n) :
    axisLine m ⊆ axisLine n := by
  obtain ⟨t,te⟩ := (axisLine_iff hm.1).mp mz
  obtain ⟨s,se⟩ := (axisLine_iff hn.1).mp nz
  have hit : (n * m⁻¹).act (Real.tanh t : ℂ) = (Real.tanh s : ℂ) := by
    rw [U.act_mul hn.1 hm.inv.1 (tanh_inside t),← te,act_inv hm.1 z.property,se]
  obtain ⟨j,eq⟩ := a.coincide (hn.mul hm.inv) hit
  intro w hw
  obtain ⟨r,re⟩ := (axisLine_iff hm.1).mp hw
  have ident := eq _ (tanh_inside r)
  rw [U.act_mul hn.1 hm.inv.1 (tanh_inside r),A_line,← re,act_inv hm.1 w.property] at ident
  exact (axisLine_iff hn.1).mpr ⟨_,ident⟩

/-- The entire inverse image consists of connected lifts indexed by
deck transformations. The indexing need not be injective. -/
theorem axis_lines (a : Bands.AxisCover g p) :
    (∀ m n : {m : U // Deck p m}, axisLine m.val = axisLine n.val ∨
      Disjoint (axisLine m.val) (axisLine n.val)) ∧
    (∀ m : {m : U // Deck p m}, IsPreconnected (axisLine m.val)) ∧
    (disk.domRestrict p) ⁻¹' g.trace = ⋃ m : {m : U // Deck p m}, axisLine m.val := by
  refine ⟨?_,fun m => axisLine_preconnected m.property.1,?_⟩
  · intro m n
    by_cases dj : Disjoint (axisLine m.val) (axisLine n.val)
    · exact Or.inr dj
    obtain ⟨z,mz,nz⟩ := not_disjoint_iff.mp dj
    exact Or.inl (Set.Subset.antisymm (line_inclusion a m.property n.property mz nz)
      (line_inclusion a n.property m.property nz mz))
  · ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨t,ht⟩
      have eq : p (Real.tanh t : ℂ) = p z := (a.line t).trans ht
      obtain ⟨m,hm,hit⟩ := same_fiber a.cov a.hol (tanh_inside t) z.property eq
      exact ⟨⟨m,hm⟩,(axisLine_iff hm.1).mpr ⟨t,hit⟩⟩
    · rintro ⟨m,hm⟩
      obtain ⟨t,hit⟩ := (axisLine_iff m.property.1).mp hm
      exact ⟨t,(a.line t).symm.trans ((congrArg p hit.symm).trans (m.property.2 _ z.property))⟩

end Surface.Collar.Holonomy
end
