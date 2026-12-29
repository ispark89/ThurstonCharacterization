/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Rationality
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section
/-! # Automorphisms of the standard Riemann sphere
A holomorphic homeomorphism is biholomorphic. In coordinates placing the
pole at infinity it is affine, hence determined by three points.
-/
open Set Topology Filter Polynomial
open scoped OnePoint Manifold

namespace Thurston.Sphere
noncomputable section

/-- A holomorphic homeomorphism of the sphere has holomorphic inverse. -/
theorem inverse_holomorphic {h : Y ≃ₜ Y} (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm := by
  apply mdiff_of_lift (f := id) h.symm mdifferentiable_id dh (fun z => h.apply_symm_apply z)
  exact fun z => finite_singleton z

theorem automorphism_rational {h : Y ≃ₜ Y} (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) :
    RationalOnSphere h :=
  rationalOnSphere_of_mdifferentiable dh ((finite_singleton _).preimage h.injective.injOn)

/-- With no finite poles the affine coordinate is a polynomial. -/
theorem polynomial_of_total_infty {T : Y → Y}
    (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T) (inf : ∀ z, T z = ∞ ↔ z = ∞) :
    ∃ p : ℂ[X], ∀ z : ℂ, T (z : Y) = ((p.eval z : ℂ) : Y) := by
  have reg (z : ℂ) : T (z : Y) ≠ ∞ := mt (inf _).mp (OnePoint.coe_ne_infty _)
  have d : Differentiable ℂ (affine T) := fun z => (affine_analytic dh z (reg z)).differentiableAt
  have fin : (T ⁻¹' {∞}).Finite := (finite_singleton _).subset fun z => (inf z).mp
  obtain ⟨_, hg⟩ := affine_growth dh fin
  obtain ⟨p, _, hp⟩ := d.exists_eq_polynomial_eval_of_isBigO_pow hg
  refine ⟨p, fun z => ?_⟩
  rw [← show affine T z = p.eval z from congrFun hp z]
  exact (south.left_inv (show T (z : Y) ∈ south.source by rw [south_source]; exact reg z)).symm

private theorem polynomial_at_infty {h : Y ≃ₜ Y} (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hi : h ∞ = ∞) : ∃ p : ℂ[X], ∀ z : ℂ, h (z : Y) = ((p.eval z : ℂ) : Y) :=
  polynomial_of_total_infty dh (fun z => by rw [← hi, h.injective.eq_iff, hi])

theorem affine_at_infty {h : Y ≃ₜ Y} (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hi : h ∞ = ∞) : ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, h (z : Y) = ((a*z+b : ℂ) : Y) := by
  obtain ⟨p, hp⟩ := polynomial_at_infty dh hi
  obtain ⟨q, hq⟩ := polynomial_at_infty (inverse_holomorphic dh) (h.symm_apply_eq.mpr hi.symm)
  have eq : p.comp q = X := by
    apply Polynomial.funext
    intro z
    rw [eval_comp, eval_X]
    apply OnePoint.coe_injective
    rw [← hp, ← hq, h.apply_symm_apply]
  have e := congrArg Polynomial.natDegree eq
  rw [natDegree_comp, natDegree_X] at e
  obtain ⟨a, na, b, ea⟩ := Polynomial.natDegree_eq_one.mp (show p.natDegree = 1 from Nat.eq_one_of_dvd_one ⟨_, e.symm⟩)
  refine ⟨a, b, na, fun z => ?_⟩
  rw [hp, ← ea, eval_add, eval_mul, eval_C, eval_X, eval_C]

/-- Inversion interchanges the two centers of the standard atlas. -/
def flip : Y → Y
  | ∞ => ((0 : ℂ) : Y)
  | (z : ℂ) => fromNorth z

theorem flip_cont : Continuous flip := by
  apply (OnePoint.continuous_iff flip).mpr
  refine ⟨?_, continuous_fromNorth⟩
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  apply (OnePoint.continuous_coe.continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr'
  filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
  exact (ite_eq_right hz).symm

theorem flip_flip (x : Y) : flip (flip x) = x := by
  induction x using OnePoint.rec with
  | infty => simp [flip, fromNorth]
  | coe z =>
    by_cases hz : z = 0
    · subst z; simp [flip, fromNorth]
    simp [flip, fromNorth, hz]

def inversion : Y ≃ₜ Y where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  continuous_toFun := flip_cont
  continuous_invFun := flip_cont

theorem inversion_rational : RationalOnSphere inversion := by
  refine ⟨flip_cont, 1, X, X_ne_zero, isCoprime_one_left, fun z => ?_⟩
  change fromNorth z = _
  simp only [fromNorth, eval_X, eval_one, one_div]

theorem send_to_infty (x : Y) :
    ∃ t : Y ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) t ∧ t x = ∞ := by
  induction x using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, mdifferentiable_id, rfl⟩
  | coe z =>
    let u := (Homeomorph.addRight (-z)).onePointCongr
    have hu : RationalOnSphere u := by
      refine ⟨u.continuous, X + C (-z), 1, one_ne_zero, isCoprime_one_right, fun w => ?_⟩
      simp only [eval_one, one_ne_zero, ite_false, div_one, eval_add, eval_X, eval_C]
      rfl
    refine ⟨u.trans inversion, inversion_rational.mdifferentiable.comp hu.mdifferentiable, ?_⟩
    change fromNorth (z + -z) = ∞
    simp [fromNorth]

theorem fixes_three_infty {h : Y ≃ₜ Y} (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hi : h ∞ = ∞) {x y : Y} (hx : x ≠ ∞) (hy : y ≠ ∞) (ne : x ≠ y)
    (fx : h x = x) (fy : h y = y) (z : Y) : h z = z := by
  obtain ⟨a, b, _, he⟩ := affine_at_infty dh hi
  obtain ⟨u, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy
  have hu : a*u+b = u := OnePoint.coe_injective ((he u).symm.trans fx)
  have hv : a*v+b = v := OnePoint.coe_injective ((he v).symm.trans fy)
  have ha : a = 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (show u ≠ v from fun e => ne (congrArg OnePoint.some e)))
    rw [mul_sub, one_mul]
    exact (add_sub_add_right_eq_sub _ _ b).symm.trans (congrArg₂ (· - ·) hu hv)
  have hb : b = 0 := by simpa [ha] using hu
  induction z using OnePoint.rec with
  | infty => exact hi
  | coe w => simp [he, ha, hb]

/-- Rigidity of normalization by three distinct marked points. -/
theorem fixes_three {h : Y ≃ₜ Y} (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    {p x y : Y} (px : p ≠ x) (py : p ≠ y) (xy : x ≠ y)
    (fp : h p = p) (fx : h x = x) (fy : h y = y) (z : Y) : h z = z := by
  obtain ⟨t, dt, tp⟩ := send_to_infty p
  let k := (t.symm.trans h).trans t
  have dk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k := dt.comp (dh.comp (inverse_holomorphic dt))
  have eq (s : Y) : k (t s) = t (h s) := by simp [k]
  have e : k ∞ = ∞ := by rw [← tp, eq, fp]
  have kc := fixes_three_infty dk e (x := t x) (y := t y)
    (fun w => px (t.injective (tp.trans w.symm)))
    (fun w => py (t.injective (tp.trans w.symm))) (t.injective.ne xy)
    (by rw [eq, fx]) (by rw [eq, fy]) (t z)
  rw [eq] at kc
  exact t.injective kc

theorem eq_of_three {h k : Y ≃ₜ Y} (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (dk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k) {p x y : Y} (px : p ≠ x) (py : p ≠ y) (xy : x ≠ y)
    (fp : h p = k p) (fx : h x = k x) (fy : h y = k y) : h = k := by
  have aux (z : Y) (e : h z = k z) : (h.trans k.symm) z = z :=
    k.symm_apply_eq.mpr e
  ext z
  exact k.symm_apply_eq.mp (fixes_three (h := h.trans k.symm) ((inverse_holomorphic dk).comp dh)
    px py xy (aux _ fp) (aux _ fx) (aux _ fy) z)

end
end Thurston.Sphere
