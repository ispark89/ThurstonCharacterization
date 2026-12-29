/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.Collar
public import Foundations.HyperbolicSurfaces.Collar.Cyclic

@[expose] public section
/-! # Collar estimates and short geodesics, DH §6 -/
open Set
open scoped Manifold ContDiff
noncomputable section
namespace Surface
open Collar

section
variable {X : Type} [TopologicalSpace X] [hT : T2Space X] [ChartedSpace ℂ X]
  [hM : IsManifold 𝓘(ℂ) ω X] {C : Cover X}

include hT hM

omit hT hM in
/-- Simultaneous collar theorem, in the normalization of DH p. 278. -/
theorem External.simultaneous_collar (_haus : T2Space X) (_analytic : IsManifold 𝓘(ℂ) ω X)
    {n : ℕ} (g : Fin n → ClosedGeodesic C)
    (hs : ∀ i, (g i).Simple)
    (hd : ∀ i j, i ≠ j → Disjoint (g i).trace (g j).trace) :
    ∃ U : Fin n → Set X, (∀ i, IsModelCollar (g i) (U i)) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
  let := _haus
  let := _analytic
  exact Holonomy.Bands.simultaneous g hs hd

/-- DH Theorem 6.3, p. 278. Simultaneous collar lemma. -/
theorem _root_.HyperbolicSurface.theorem_6_3 {n : ℕ} (g : Fin n → ClosedGeodesic C)
    (hs : ∀ i, (g i).Simple)
    (hd : ∀ i j, i ≠ j → Disjoint (g i).trace (g j).trace) :
    ∃ U : Fin n → Set X, (∀ i, IsModelCollar (g i) (U i)) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (U j) :=
  External.simultaneous_collar hT hM g hs hd

omit hT hM in
/-- The two distinct directions return as an unordered pair. Disk
holonomy and the trace descent argument handle both permutations. -/
theorem External.return_product (_haus : T2Space X) (_analytic : IsManifold 𝓘(ℂ) ω X)
    (g h : ClosedGeodesic C) (s t a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (base : g.path s = h.path t)
    (forward : ∃ u : ℝ, g.path (s + u) ≠ h.path (t + u))
    (backward : ∃ u : ℝ, g.path (s + u) ≠ h.path (t - u))
    (returns : ({fun u => g.path (s + a + u), fun u => h.path (t + b + u)} : Set (ℝ → X)) =
      {fun u => g.path (s + u), fun u => h.path (t + u)}) :
    1 ≤ Real.sinh a * Real.sinh b := by
  let := _haus
  let := _analytic
  exact Holonomy.product_bound g h s t a b ha hb base forward backward returns

/-- Distinct intersecting closed geodesics give two full return loops. -/
theorem _root_.HyperbolicSurface.intersection_product (g h : ClosedGeodesic C)
    (hne : g.trace ≠ h.trace) (meet : ¬ Disjoint g.trace h.trace) :
    1 ≤ Real.sinh g.length * Real.sinh h.length := by
  obtain ⟨_, ⟨s, rfl⟩, ⟨t, he⟩⟩ := Set.not_disjoint_iff.mp meet
  apply External.return_product hT hM g h s t _ _ g.pos h.pos he.symm
  · by_contra! e
    apply hne
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨_, (e (r-s)).symm.trans (by ring_nf)⟩
    · rintro ⟨r, rfl⟩
      exact ⟨_, (e (r-t)).trans (by ring_nf)⟩
  · by_contra! e
    apply hne
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨_, (e (r-s)).symm.trans (by ring_nf)⟩
    · rintro ⟨r, rfl⟩
      exact ⟨_, (e (t-r)).trans (by ring_nf)⟩
  · have shift (z : ClosedGeodesic C) (r : ℝ) :
        (fun u => z.path (r + z.length + u)) = (fun u => z.path (r + u)) := by
      funext u
      rw [add_right_comm]
      exact z.periodic _
    rw [shift, shift]

/-- DH Corollary 6.5, p. 279. -/
theorem _root_.HyperbolicSurface.corollary_6_5 (g h : ClosedGeodesic C) (_hg : g.Simple) (_hh : h.Simple)
    (hl : h.length < 2 * eta g.length) : g.EqualOrDisjoint h := by
  by_contra he
  have hmul := HyperbolicSurface.intersection_product g h
    (fun e => he (.inl e)) (fun dis => he (.inr dis))
  have ht : h.length < Real.arsinh (Real.sinh g.length)⁻¹ := by
    unfold eta at hl
    linarith
  have hs := Real.sinh_strictMono ht
  rw [Real.sinh_arsinh] at hs
  have positive := Real.sinh_pos_iff.mpr g.pos
  exact hmul.not_gt ((mul_lt_mul_of_pos_left hs positive).trans_eq
    (mul_inv_cancel₀ positive.ne'))

end

/-- Split a transverse self-intersection into two positive return times.
The time difference must first be reduced modulo the primitive period.
The same based-loop estimate now applies with the two germs exchanged. -/
theorem _root_.HyperbolicSurface.self_crossing_bound
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] (D : Cover Y) (g : ClosedGeodesic D) :
    g.CrossesItself → 2 * shortLimit ≤ g.length := by
  rintro ⟨s, t, base, forward, backward⟩
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ico g.pos (t - s) 0
  let a := t - s - m • g.length
  let b := g.length - a
  have per : Function.Periodic g.path g.length := g.periodic
  have shift₁ : (fun u => g.path (s + a + u)) = (fun u => g.path (t + u)) := by
    funext u
    rw [show s + a + u = t + u - m • g.length by unfold a; abel]
    exact per.sub_zsmul_eq _
  have shift₂ : (fun u => g.path (t + b + u)) = (fun u => g.path (s + u)) := by
    funext u
    rw [show t + b + u = s + u + m • g.length + g.length by unfold b a; abel]
    exact (per _).trans (per.zsmul m _)
  have ha : 0 < a := by
    refine lt_of_le_of_ne hm.1 ?_
    intro he
    obtain ⟨u, hu⟩ := forward
    rw [← he, add_zero] at shift₁
    exact hu (congrFun shift₁ u)
  have hb : 0 < b := sub_pos.mpr (by simpa only [zero_add] using hm.2)
  have mul := External.return_product inferInstance inferInstance g g s t a b
    ha hb base forward backward (by rw [shift₁, shift₂, Set.pair_comm])
  have add : a + b = 2 * (g.length / 2) := by unfold b; ring
  have lower := Real.one_le_cosh (a-b)
  rw [Real.cosh_sub] at lower
  have e := congrArg Real.cosh add
  rw [Real.cosh_add, Real.cosh_two_mul, Real.cosh_sq] at e
  have h : 1 ≤ Real.sinh (g.length / 2) := by
    have pos := Real.sinh_pos_iff.mpr (half_pos g.pos)
    nlinarith
  have eq : shortLimit = Real.arsinh 1 := by
    unfold shortLimit Real.arsinh
    rw [one_pow, one_add_one_eq_two, add_comm]
  have le := Real.arsinh_strictMono.monotone h
  rw [Real.arsinh_sinh] at le
  linarith

theorem shortLimit_eq : shortLimit = Real.arsinh 1 := by
  unfold shortLimit Real.arsinh
  rw [one_pow, one_add_one_eq_two, add_comm]

theorem shortLimit_pos : 0 < shortLimit := by
  rw [shortLimit_eq, Real.arsinh_pos_iff]
  exact zero_lt_one

theorem shortLimit_eta : 2 * eta shortLimit = shortLimit := by
  unfold eta
  rw [shortLimit_eq, Real.sinh_arsinh, inv_one]
  ring

/-- Only the lower bound is needed in the short-curve arguments.
There is no dependency on the two optimality examples. -/
theorem short_separation : ShortSeparation shortLimit := by
  intro Y _ _ _ _ D a b ha hb
  have simple (g : ClosedGeodesic D) (hg : g.length < shortLimit) : g.Simple := by
    apply g.simple_of_noCrossing
    intro hx
    linarith [HyperbolicSurface.self_crossing_bound Y D g hx, shortLimit_pos]
  apply HyperbolicSurface.corollary_6_5 a b (simple a ha) (simple b hb)
  have ht := proposition_6_1_b (show a.length ∈ Set.Ioi 0 from a.pos)
    (show shortLimit ∈ Set.Ioi 0 from shortLimit_pos) ha
  linarith [shortLimit_eta]

end Surface
end
