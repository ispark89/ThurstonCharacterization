/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Rigidity
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section
/-! # What strict distance decrease by an iterate implies

The metric and strict decrease are hypotheses. No Lipschitz constant below
one is required. Even without assuming continuity of the original map, a
limit of any subsequence of an orbit must be its unique fixed point.
-/
open Surface Topology Filter Set Function
namespace Thurston

variable {X : Type*} [MetricSpace X] {f : X → X}

/-- A single positive iterate strictly shortens every nontrivial distance. -/
def StrictIterate (f : X → X) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ x y, x ≠ y → dist (f^[k] x) (f^[k] y) < dist x y

namespace StrictIterate

private theorem uniq {g : X → X} (h : ∀ x y, x ≠ y → dist (g x) (g y) < dist x y)
    {x y : X} (hx : IsFixedPt g x) (hy : IsFixedPt g y) : x = y := by
  by_contra hn
  have lt := h x y hn
  rw [hx.eq, hy.eq] at lt
  exact lt_irrefl _ lt

theorem unique (h : StrictIterate f) (x y : X) (hx : IsFixedPt f x) (hy : IsFixedPt f y) :
    x = y := by
  obtain ⟨k, _, hs⟩ := h
  exact uniq hs (hx.iterate k) (hy.iterate k)

private theorem nonexpanding {g : X → X} (h : ∀ x y, x ≠ y → dist (g x) (g y) < dist x y) :
    LipschitzWith 1 g := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  by_cases eq : x = y
  · simp [eq]
  exact (h x y eq).le

/-- Two sufficiently late terms of a subsequence are separated by
a positive multiple of k iterates. -/
private theorem same_residue {k : ℕ} (hk : 0 < k) {φ : ℕ → ℕ}
    (hm : StrictMono φ) (N : ℕ) :
    ∃ i j m : ℕ, N ≤ i ∧ N ≤ j ∧ φ j = k * (m + 1) + φ i := by
  let r := fun i : ℕ => (⟨φ (N+i) % k, Nat.mod_lt _ hk⟩ : Fin k)
  obtain ⟨a, b, ne, he⟩ := Finite.exists_ne_map_eq_of_infinite r
  have aux (i j : ℕ) (lt : i < j) (eq : r i = r j) :
      ∃ m, φ (N+j) = k * (m + 1) + φ (N+i) := by
    have hmod : φ (N+i) % k = φ (N+j) % k := congrArg Fin.val eq
    have hlt := hm (Nat.add_lt_add_left lt N)
    have hi := Nat.mod_add_div (φ (N+i)) k
    have hj := Nat.mod_add_div (φ (N+j)) k
    have hdiv : φ (N+i) / k < φ (N+j) / k := by
      apply (Nat.mul_lt_mul_left hk).mp
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hdiv
    refine ⟨m, ?_⟩
    rw [hm, mul_add, Nat.mul_succ] at hj
    rw [mul_add, mul_one]
    omega
  rcases lt_or_gt_of_ne ne with lt | gt
  · obtain ⟨m, h⟩ := aux a b lt he
    exact ⟨N+a, N+b, m, Nat.le_add_right _ _, Nat.le_add_right _ _, h⟩
  obtain ⟨m, h⟩ := aux b a gt he.symm
  exact ⟨N+b, N+a, m, Nat.le_add_right _ _, Nat.le_add_right _ _, h⟩

/-- The displacement under the contracting iterate cannot fall below a
threshold and later exceed it along the same residue class. -/
theorem fixed_of_subseq (h : StrictIterate f) {x y : X} {φ : ℕ → ℕ}
    (hm : StrictMono φ) (ht : Tendsto (fun i => f^[φ i] x) atTop (𝓝 y)) :
    IsFixedPt f y := by
  obtain ⟨k, hk, hs⟩ := h
  let g := f^[k]
  have lip : LipschitzWith 1 g := nonexpanding hs
  have gy : g y = y := by
    by_contra hn
    obtain ⟨c, hc, hd⟩ := exists_between (hs y (g y) (Ne.symm hn))
    have gt := lip.continuous.continuousAt.tendsto.comp ht
    have ggt := lip.continuous.continuousAt.tendsto.comp gt
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((ht.dist gt).eventually_const_lt hd).and ((gt.dist ggt).eventually_lt_const hc))
    obtain ⟨i, j, m, hi, hj, he⟩ := same_residue hk hm N
    let z := f^[φ i] x
    have eq : f^[φ j] x = g^[m] (g z) := by
      rw [he, Function.iterate_add_apply, Function.iterate_mul, Function.iterate_succ_apply]
    have low : c < dist (f^[φ j] x) (g (f^[φ j] x)) := (hN j hj).1
    have up : dist (g z) (g (g z)) < c := (hN i hi).2
    have bound := (lip.iterate m).dist_le_mul (g z) (g (g z))
    simp only [one_pow, NNReal.coe_one, one_mul] at bound
    rw [eq, (Function.Commute.self_iterate g m) (g z)] at low
    exact (not_lt.mpr bound) (up.trans low)
  have fy : IsFixedPt g (f y) := ((Function.Commute.self_iterate f k) y).symm.trans (congrArg f gy)
  exact uniq (g := g) hs fy gy

theorem fixed_of_compact_returns (h : StrictIterate f) {x : X} {K : Set X}
    (hk : IsCompact K) (hr : ∃ᶠ n : ℕ in atTop, f^[n] x ∈ K) :
    ∃ y ∈ K, IsFixedPt f y := by
  obtain ⟨y, hy, φ, hm, ht⟩ := hk.tendsto_subseq' (x := fun n => f^[n] x) hr
  exact ⟨y, hy, h.fixed_of_subseq hm ht⟩

theorem escapes (h : StrictIterate f) (noFix : ¬ ∃ y, IsFixedPt f y)
    (x : X) {K : Set X} (hk : IsCompact K) : ∀ᶠ n : ℕ in atTop, f^[n] x ∉ K := by
  by_contra he
  obtain ⟨y, _, hy⟩ := h.fixed_of_compact_returns (x := x) hk
    (by simpa using not_eventually.mp he)
  exact noFix ⟨y, hy⟩

/-- No properness assumption is needed for convergence if the first iterate
is nonexpanding and a subsequence converges. -/
theorem tendsto_of_subseq (h : StrictIterate f) (lip : LipschitzWith 1 f)
    {x y : X} {φ : ℕ → ℕ} (hm : StrictMono φ)
    (ht : Tendsto (fun i => f^[φ i] x) atTop (𝓝 y)) :
    Tendsto (fun n => f^[n] x) atTop (𝓝 y) := by
  have hy := h.fixed_of_subseq hm ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp ht ε he).exists
  filter_upwards [eventually_ge_atTop (φ i)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply]
  have le := (lip.iterate m).dist_le_mul (f^[φ i] x) y
  simp only [one_pow, NNReal.coe_one, one_mul, (hy.iterate m).eq] at le
  exact le.trans_lt hi

end StrictIterate

namespace ThurstonMap
variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {F : ThurstonMap S} [MetricSpace (TeichmullerSpace S F.P)]

theorem rigidity_of_strictIterate (hyp : F.HyperbolicOrbifold) (h : StrictIterate F.sigma)
    {R T : Sphere.Y → Sphere.Y} (hr : Realizes F R) (ht : Realizes F T) : MobiusConjugate R T :=
  rigidity_of_unique_fixedPoint hyp h.unique hr ht

theorem rational_of_uniformizable_subseq (h : StrictIterate F.sigma)
    {x : TeichmullerSpace S F.P} {M : MarkedRiemannSurface S F.P}
    (hu : Uniformizable M) {φ : ℕ → ℕ} (hm : StrictMono φ)
    (ht : Tendsto (fun i => F.sigma^[φ i] x) atTop (𝓝 (TeichmullerSpace.mk M))) :
    RationalRealization F :=
  F.rational_iff_uniformizable_fixedPoint.mpr ⟨M, hu, h.fixed_of_subseq hm ht⟩

theorem rational_of_compact_returns (h : StrictIterate F.sigma)
    (hu : ∀ M : MarkedRiemannSurface S F.P, Uniformizable M)
    {x : TeichmullerSpace S F.P} {K : Set (TeichmullerSpace S F.P)}
    (hk : IsCompact K) (hr : ∃ᶠ n : ℕ in atTop, F.sigma^[n] x ∈ K) :
    RationalRealization F := by
  obtain ⟨y, _, hy⟩ := h.fixed_of_compact_returns (x := x) hk hr
  exact (F.rational_iff_fixedPoint hu).mpr ⟨y, hy⟩

end ThurstonMap
end Thurston
