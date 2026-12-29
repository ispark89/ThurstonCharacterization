/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Quadratic
public import TeichmullerSpace.FourPoints

@[expose] public section
/-! # A four-point example with hyperbolic orbifold

The critical orbit of zero under z ↦ z² + i is
0 ↦ i ↦ -1+i ↦ -i ↦ -1+i. Infinity is a fixed critical point.
-/
open Surface Set Complex
open scoped OnePoint
namespace Thurston.Example
open Sphere Quadratic
open scoped Thurston.Sphere
noncomputable section

def marks : Set Y := {∞, (I : Y), ((-1 + I : ℂ) : Y), ((-I : ℂ) : Y)}

theorem zero_to_I : poly I ((0 : ℂ) : Y) = (I : Y) := by simp
theorem I_to_cycle : poly I (I : Y) = ((-1 + I : ℂ) : Y) := by simp
theorem cycle_next : poly I ((-1 + I : ℂ) : Y) = ((-I : ℂ) : Y) := by
  rw [poly_coe, OnePoint.coe_eq_coe]
  linear_combination Complex.I_sq
theorem cycle_back : poly I ((-I : ℂ) : Y) = ((-1 + I : ℂ) : Y) := by simp

theorem forward : Set.MapsTo (poly I) marks marks := by
  intro y hy
  rcases hy with rfl | rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl I_to_cycle))
  · exact Or.inr (Or.inr (Or.inr cycle_next))
  · change y = ((-I : ℂ) : Y) at h
    subst y
    exact Or.inr (Or.inr (Or.inl cycle_back))

theorem orbit : postcritical (poly I) Quadratic.multiplicity = marks := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, n, rfl⟩
    rw [Function.iterate_succ_apply]
    apply (forward.iterate n)
    have h : x = ∞ ∨ x = ((0 : ℂ) : Y) := by
      by_contra hn
      simp [Quadratic.multiplicity, hn] at hx
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl zero_to_I)
  · have h0 : (I : Y) ∈ postcritical (poly I) Quadratic.multiplicity :=
      ⟨((0 : ℂ) : Y), by simp, 0, zero_to_I⟩
    have h1 := postcritical_forward _ _ h0
    rw [I_to_cycle] at h1
    have h2 := postcritical_forward _ _ h1
    rw [cycle_next] at h2
    intro y hy
    rcases hy with rfl | rfl | rfl | h
    · exact ⟨∞, by simp [Quadratic.multiplicity], 0, rfl⟩
    · exact h0
    · exact h1
    · exact (show y = ((-I : ℂ) : Y) from h).symm ▸ h2

theorem pcf : (postcritical (poly I) Quadratic.multiplicity).Finite := by
  rw [orbit, marks]
  exact (((finite_singleton _).insert _).insert _).insert _

/-- The concrete, fully bundled Thurston map z ↦ z² + i. -/
def F : ThurstonMap Y := ofPCF I pcf

theorem postcritical_eq : F.P = marks := orbit

theorem four_marks : F.P.ncard = 4 := by
  have h₁ : I ≠ -1 + I := by
    intro h
    have e := congrArg Complex.re h
    norm_num at e
  have h₂ : I ≠ -I := by
    intro h
    have e := congrArg Complex.im h
    norm_num at e
  have h₃ : (-1 + I : ℂ) ≠ -I := by
    intro h
    have e := congrArg Complex.re h
    norm_num at e
  rw [postcritical_eq, marks, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp [h₁, h₂]),
    Set.ncard_insert_of_notMem (by simp [h₃]), Set.ncard_singleton]

theorem hyperbolic : F.HyperbolicOrbifold := by
  apply (F.hyperbolic_four_iff four_marks).mpr
  have hw := F.weight_fixed_critical (x := ∞) rfl
    (show 1 < Quadratic.multiplicity ∞ by simp [Quadratic.multiplicity])
  exact ⟨∞, by rw [postcritical_eq]; exact Or.inl rfl, by rw [hw]; decide⟩

theorem realized : RationalRealization F := ⟨poly I, realizes I pcf⟩

theorem fixedPoint : Function.IsFixedPt F.sigma (basepoint F.P) := fixed I pcf

end
end Thurston.Example
