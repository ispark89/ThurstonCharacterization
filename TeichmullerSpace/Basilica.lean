/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Quadratic
public import TeichmullerSpace.Periodic
public import TeichmullerSpace.CycleRigidity
public import TeichmullerSpace.Jordan
public import TeichmullerSpace.GlobalDegree

@[expose] public section
/-! # Both conclusions for the basilica polynomial

The map is bundled from local power models alone, with the critical point
at zero witnessing nontrivial degree. The absence of an obstruction follows
from separation. Rigidity follows from normalization of the ramified cycle.
-/
open Set Surface
open scoped OnePoint
namespace Thurston.Basilica
open Quadratic Sphere
open scoped Thurston.Sphere
noncomputable section

abbrev zeroPt : Y := ((0 : ℂ) : Y)
abbrev minusOne : Y := ((-1 : ℂ) : Y)
def marks : Set Y := {∞, zeroPt, minusOne}

theorem at_zero : poly (-1) zeroPt = minusOne := by simp [zeroPt, minusOne]
theorem at_minusOne : poly (-1) minusOne = zeroPt := by simp [zeroPt, minusOne]

theorem forward : Set.MapsTo (poly (-1)) marks marks := by
  intro z hz
  rcases hz with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr at_zero)
  · change z = minusOne at h
    subst z
    exact Or.inr (Or.inl at_minusOne)

theorem orbit : postcritical (poly (-1)) Quadratic.multiplicity = marks := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, n, rfl⟩
    have h : x = ∞ ∨ x = zeroPt := by
      by_contra hn
      simp [Quadratic.multiplicity, hn] at hx
    exact (forward.iterate (n+1)) (h.imp_right Or.inl)
  · have hy : minusOne ∈ postcritical (poly (-1)) Quadratic.multiplicity :=
      ⟨zeroPt, by simp [zeroPt], 0, at_zero⟩
    have hx := postcritical_forward _ _ hy
    rw [at_minusOne] at hx
    intro z hz
    rcases hz with rfl | rfl | h
    · exact ⟨∞, by simp [Quadratic.multiplicity], 0, rfl⟩
    · exact hx
    · exact (show z = minusOne from h).symm ▸ hy

theorem pcf : (postcritical (poly (-1)) Quadratic.multiplicity).Finite := by
  rw [orbit, marks]
  exact ((finite_singleton _).insert _).insert _

def F : ThurstonMap Y :=
  ThurstonMap.ofPowerModels ⟨Homeomorph.refl _⟩ _ _ (model (-1))
    ⟨zeroPt, by simp [zeroPt]⟩ pcf

theorem agrees : F = ofPCF (-1) pcf := ThurstonMap.ext_f rfl
theorem degree_two : F.degree = 2 := by rw [agrees]; rfl
theorem postcritical_eq : F.P = marks := orbit

theorem three_marks : F.P.ncard = 3 := by
  rw [postcritical_eq, marks, Set.ncard_insert_of_notMem (by simp [zeroPt, minusOne]),
    Set.ncard_pair (by simp [zeroPt, minusOne])]

theorem all_infinite : ∀ z ∈ F.P, F.weight z = 0 := by
  have a := F.weight_periodic_critical (x := ∞) (n := 1) (by decide) rfl
    (show 1 < Quadratic.multiplicity ∞ by simp [Quadratic.multiplicity])
  have b := F.weight_periodic_critical (x := zeroPt) (n := 2) (by decide)
    (show poly (-1) (poly (-1) zeroPt) = zeroPt by rw [at_zero, at_minusOne])
    (show 1 < Quadratic.multiplicity zeroPt by simp [zeroPt])
  have c := F.weight_forward_zero b
  rw [show F.f zeroPt = minusOne from at_zero] at c
  rw [postcritical_eq]
  intro z hz
  rcases hz with rfl | rfl | h
  · exact a
  · exact b
  · exact (show z = minusOne from h).symm ▸ c

theorem hyperbolic : F.HyperbolicOrbifold :=
  F.hyperbolic_three_zero three_marks all_infinite

theorem noObstruction : ¬ HasObstruction F := F.noObstruction_of_three three_marks.le

theorem realization : Realizes F (poly (-1)) := by
  rw [agrees]
  exact realizes _ _

theorem fixedPoint : Function.IsFixedPt F.sigma (basepoint F.P) := by
  rw [agrees]
  exact fixed _ _

theorem characterization : RationalRealization F ↔ ¬ HasObstruction F :=
  ⟨fun _ => noObstruction, fun _ => ⟨_, realization⟩⟩

theorem portrait : TwoCycle F ∞ zeroPt minusOne where
  px := OnePoint.infty_ne_coe _
  py := OnePoint.infty_ne_coe _
  xy := by simp [zeroPt, minusOne]
  mp := by rw [postcritical_eq]; exact Or.inl rfl
  mx := by rw [postcritical_eq]; exact Or.inr (Or.inl rfl)
  my := by rw [postcritical_eq]; exact Or.inr (Or.inr rfl)
  total z := Set.ext_iff.mp (fiber_infty (-1)) z
  ramified z := by
    have e := fiber_at (-1) 0
    rw [neg_zero, Set.insert_eq_of_mem (Set.mem_singleton _), at_zero] at e
    exact Set.ext_iff.mp e z
  back := at_minusOne

/-- Every rational realization is Möbius conjugate to z² − 1. -/
theorem unique_model {R : Y → Y} (hr : Realizes F R) : MobiusConjugate R (poly (-1)) :=
  portrait.rigidity hr realization

theorem rigidity {R T : Y → Y} (hr : Realizes F R) (ht : Realizes F T) :
    MobiusConjugate R T := portrait.rigidity hr ht

end
end Thurston.Basilica
