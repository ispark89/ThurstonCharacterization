/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Poles
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

/-! # Rationality by clearing poles and applying Liouville's theorem -/
open Topology Filter Set Asymptotics Bornology Polynomial
open scoped Manifold OnePoint
namespace Thurston
open Sphere
open scoped Thurston.Sphere

/-- Clear the finite poles with their exact orders. The resulting entire
function does not vanish at any zero of the denominator. -/
theorem Sphere.clearPoles {R : Y → Y} (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R)
    (hf : (R ⁻¹' {∞}).Finite) :
    ∃ (q : ℂ[X]) (u : ℂ → ℂ), q ≠ 0 ∧ Differentiable ℂ u ∧
      (∀ z : ℂ, eval z q = 0 ↔ R (z : Y) = ∞) ∧
      (∀ z : ℂ, R (z : Y) = ∞ → u z ≠ 0) ∧
      (∀ z : ℂ, R (z : Y) ≠ ∞ → u z = eval z q * affine R z) := by
  classical
  let T := (hf.preimage (OnePoint.coe_injective.injOn (s := _))).toFinset
  have mem (c : ℂ) : c ∈ T ↔ R (c : Y) = ∞ := Set.Finite.mem_toFinset _
  have germ (c : ℂ) (hc : c ∈ T) : ∃ (n : ℕ) (g : ℂ → ℂ),
      0 < n ∧ AnalyticAt ℂ g c ∧ g c ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] c, g z = (z - c)^n * affine R z := by
    have t := poleGerm h hf c ((mem c).mp hc)
    simp only [chart_coe, south_coe, south_symm] at t
    exact t
  choose! n g hn hg ng eg using germ
  let r (c : ℂ) : ℂ[X] := (X - C c) ^ n c
  let q := ∏ c ∈ T, r c
  let s (c : ℂ) := ∏ a ∈ T.erase c, r a
  have qeq (c : ℂ) (hc : c ∈ T) (z : ℂ) :
      eval z q = eval z (s c) * (z - c) ^ n c := by
    unfold q
    rw [← T.prod_erase_mul r hc, eval_mul]
    simp only [s, r, eval_pow, eval_sub, eval_X, eval_C]
  have nonzero (U : Finset ℂ) (z : ℂ) (hz : z ∉ U) :
      eval z (∏ a ∈ U, r a) ≠ 0 := by
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    simp only [r, eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (by rintro rfl; contradiction))
  let u := fun z : ℂ => if z ∈ T then eval z (s z) * g z z else eval z q * affine R z
  have eq (z : ℂ) (hz : z ∉ T) : u z = eval z q * affine R z := ite_eq_right hz
  refine ⟨q, u, (monic_prod_of_monic T r (fun c _ => (monic_X_sub_C c).pow _)).ne_zero,
    ?_, ?_, ?_, fun z hz => eq z (mt (mem z).mp hz)⟩
  · intro c
    by_cases hc : c ∈ T
    · apply ((s c).differentiableAt.mul (hg c hc).differentiableAt).congr_of_eventuallyEq
      have hh := eventually_nhdsWithin_iff.mp (eg c hc)
      have ho : (↑T \ ({c} : Set ℂ))ᶜ ∈ 𝓝 c :=
        T.finite_toSet.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [hh, ho] with z hz he
      change u z = eval z (s c) * g c z
      by_cases hz' : z = c
      · subst z; exact ite_eq_left hc
      rw [eq z (fun hh => he ⟨hh, hz'⟩), qeq c hc, hz hz', mul_assoc]
    · apply (q.differentiableAt.mul (affine_analytic h c (mt (mem c).mpr hc)).differentiableAt).congr_of_eventuallyEq
      filter_upwards [T.finite_toSet.isClosed.isOpen_compl.mem_nhds hc] with z hz
      exact eq z hz
  · intro z
    rw [← mem]
    refine ⟨fun e => by_contra fun hn => nonzero T z hn e, fun hz => ?_⟩
    rw [qeq z hz, sub_self, zero_pow (hn z hz).ne', mul_zero]
  · intro z hz
    have hz' := (mem z).mpr hz
    rw [show u z = eval z (s z) * g z z from ite_eq_left hz']
    exact mul_ne_zero (nonzero _ _ (Finset.notMem_erase _ _)) (ng z hz')

/-- The hypothesis on the pole fiber excludes the constant infinity map.
For a Thurston square it follows directly from finiteness of the fibers of F. -/
theorem rationalOnSphere_of_mdifferentiable {R : Y → Y}
    (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R) (hf : (R ⁻¹' {∞}).Finite) :
    RationalOnSphere R := by
  obtain ⟨q, u, hq, du, roots, nz, eq⟩ := clearPoles h hf
  obtain ⟨n, hn⟩ := affine_growth h hf
  have off : ∀ᶠ z : ℂ in cobounded ℂ, R (z : Y) ≠ ∞ :=
    (hf.preimage (OnePoint.coe_injective.injOn (s := _))).isBounded
  have growth : u =O[cobounded ℂ] (· ^ (q.natDegree + n)) := by
    apply (q.isBigO_cobounded_pow_natDegree.mul hn).congr' _ _
    · filter_upwards [off] with z hz using (eq z hz).symm
    · exact Eventually.of_forall fun z => (pow_add z _ _).symm
  obtain ⟨p, _, hu⟩ := du.exists_eq_polynomial_eval_of_isBigO_pow growth
  refine ⟨h.continuous, p, q, hq, ?_, ?_⟩
  · apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    simp only [coe_aeval_eq_eval]
    exact or_iff_not_imp_right.mpr fun he => by
      have e := nz z ((roots z).mp (not_not.mp he))
      rwa [hu] at e
  intro z
  split_ifs with hz
  · exact (roots z).mp hz
  have hr : R (z : Y) ≠ ∞ := mt (roots z).mpr hz
  have e := eq z hr
  rw [hu] at e
  change eval z p = eval z q * affine R z at e
  rw [e, mul_div_cancel_left₀ _ hz]
  exact (south.left_inv (show R (z : Y) ∈ south.source by rwa [south_source])).symm

end Thurston
