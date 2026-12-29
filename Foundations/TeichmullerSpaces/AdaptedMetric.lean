/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.MetricTools

@[expose] public section
/-! # An auxiliary strictly shrinking metric from local contraction -/
open Set Function Filter Topology
noncomputable section
namespace Surface

variable {X : Type*} [MetricSpace X]

namespace Adapted

/-- Test functions for the chain distance at scale 1/(n+1). -/
def Test (n : ℕ) (f : X → ℝ) : Prop :=
  ∀ a b, dist a b < 1 / ((n:ℝ)+1) → f b - f a ≤ dist a b

def costs (n : ℕ) (x y : X) := {r | ∃ f : X → ℝ, Test n f ∧ f y - f x = r}

def length (n : ℕ) (x y : X) := sSup (costs n x y)

theorem original (n : ℕ) (x y : X) : dist x y ∈ costs n x y := by
  refine ⟨dist x, fun a b _ => ?_, by simp⟩
  linarith [dist_triangle x a b]

variable [PreconnectedSpace X]

/-- Every pair is joined by a finite chain of short steps, giving a
common upper bound for the oscillation of all test functions. -/
theorem bounded (n : ℕ) (x y : X) : BddAbove (costs n x y) := by
  apply isPreconnected_univ.induction₂ (fun a b : X => BddAbove (costs n a b))
    _ _ _ (mem_univ x) (mem_univ y)
  · intro a _
    have pos : 0 < 1 / ((n:ℝ) + 1) := by positivity
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a pos)] with b hb
    refine ⟨dist a b, ?_⟩
    rintro _ ⟨f,t,rfl⟩
    exact t _ _ (by rw [dist_comm]; exact hb)
  · rintro a b c _ _ _ ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s+t,?_⟩
    rintro _ ⟨f,h,rfl⟩
    have fs : f b - f a ≤ s := hs ⟨f,h,rfl⟩
    have ft : f c - f b ≤ t := ht ⟨f,h,rfl⟩
    linarith
  · rintro a b _ _ ⟨s,hs⟩
    refine ⟨s,?_⟩
    rintro _ ⟨f,h,rfl⟩
    apply hs
    refine ⟨fun z => -f z,?_,by ring⟩
    intro v w e
    linarith [h w v (by rwa [dist_comm]),dist_comm v w]

theorem le_length {n : ℕ} {f : X → ℝ} (t : Test n f) (x y : X) :
    f y - f x ≤ length n x y :=
  le_csSup (bounded _ _ _) ⟨f,t,rfl⟩

omit [PreconnectedSpace X] in
theorem length_le {n : ℕ} {x y : X} {s : ℝ}
    (h : ∀ f : X → ℝ, Test n f → f y - f x ≤ s) :
    length n x y ≤ s := by
  apply csSup_le ⟨_,original n x y⟩
  rintro _ ⟨f,t,rfl⟩
  exact h f t

theorem lower (n : ℕ) (x y : X) : dist x y ≤ length n x y :=
  le_csSup (bounded n x y) (original n x y)

theorem nonneg (n : ℕ) (x y : X) : 0 ≤ length n x y := dist_nonneg.trans (lower n x y)

theorem triangle (n : ℕ) (x y z : X) :
    length n x z ≤ length n x y + length n y z := by
  apply length_le
  intro f t
  linarith [le_length t x y,le_length t y z]

theorem symm_le (n : ℕ) (x y : X) : length n x y ≤ length n y x := by
  apply length_le
  intro f t
  have h : Test n (fun z => -f z) := by
    intro v w e
    linarith [t w v (by rwa [dist_comm]),dist_comm v w]
  linarith [le_length h y x]

theorem zero (n : ℕ) (x : X) : length n x x = 0 :=
  le_antisymm (length_le (by intros; simp)) (nonneg n x x)

variable {u : X → X}

theorem lift {n : ℕ} (lip : LipschitzWith 1 u) {φ : X → ℝ}
    (saving : ∀ a b, dist a b < 1 / ((n:ℝ)+1) →
      dist (u a) (u b) + (φ b - φ a) ≤ dist a b) (x y : X) :
    length n (u x) (u y) + (φ y - φ x) ≤ length n x y := by
  apply (le_sub_iff_add_le).mp
  apply length_le
  intro f t
  have h : Test n (fun z => f (u z) + φ z) := by
    intro a b e
    have d := lip.dist_le_mul a b
    rw [NNReal.coe_one,one_mul] at d
    linarith [t (u a) (u b) (d.trans_lt e), saving a b e]
  linarith [le_length h x y]

theorem weak (lip : LipschitzWith 1 u) (n : ℕ) (x y : X) :
    length n (u x) (u y) ≤ length n x y := by
  have h (a b : X) : dist (u a) (u b) ≤ dist a b := by simpa using lip.dist_le_mul a b
  simpa using lift (n := n) (φ := fun _ => 0) lip (fun a b _ => by simpa using h a b) x y

/-- At sufficiently small scales a radial test function captures the
strict contraction in the first ball, regardless of the other endpoint. -/
theorem strong (lip : LipschitzWith 1 u) (rate : LocalRate u) (x y : X) (ne : x ≠ y) :
    ∃ n, length n (u x) (u y) < length n x y := by
  obtain ⟨k,_,k1,δ,δ0,h⟩ := rate x
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos δ0)
  let φ := fun a : X => (1-k) * min (dist a x) (δ/2)
  have saving (a b : X) (e : dist a b < 1 / ((n:ℝ)+1)) :
      dist (u a) (u b) + (φ b - φ a) ≤ dist a b := by
    dsimp only [φ]
    by_cases ha : dist a x < δ/2
    · have hb : dist b x < δ := by
        linarith [dist_triangle b a x,dist_comm a b]
      rw [min_eq_left ha.le]
      have le := min_le_left (dist b x) (δ/2)
      have ed : min (dist b x) (δ/2) ≤ dist a b + dist a x := by
        linarith [dist_triangle b a x,dist_comm a b]
      linarith [h a b (by linarith) hb, mul_le_mul_of_nonneg_left ed (sub_nonneg.mpr k1.le)]
    · rw [min_eq_right (le_of_not_gt ha)]
      have d := lip.dist_le_mul a b
      rw [NNReal.coe_one,one_mul] at d
      linarith [mul_le_mul_of_nonneg_left (min_le_right (dist b x) (δ/2)) (sub_nonneg.mpr k1.le)]
  have pos : 0 < φ y := mul_pos (sub_pos.mpr k1)
    (lt_min (dist_pos.mpr ne.symm) (half_pos δ0))
  have z : φ x = 0 := by simp [φ,min_eq_left (half_pos δ0).le]
  exact ⟨n,by linarith [lift lip saving x y]⟩


def cap (a : ℝ) := a/(1+a)

theorem cap_strict {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : cap a < cap b := by
  have hb := ha.trans h.le
  exact (div_lt_div_iff₀ (by linarith : 0 < 1+a) (by linarith : 0 < 1+b)).mpr (by linarith)

theorem cap_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : cap a ≤ cap b := by
  rcases h.eq_or_lt with e|l
  · exact e ▸ le_rfl
  exact (cap_strict ha l).le

theorem cap_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : cap (a+b) ≤ cap a + cap b := by
  unfold cap
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left ha (by linarith) (by linarith))
    (div_le_div_of_nonneg_left hb (by linarith) (by linarith))

def term (x y : X) (n : ℕ) := (1/2:ℝ)^n * cap (length n x y)

def total (x y : X) := ∑' n, term x y n

theorem term_nonneg (x y : X) (n : ℕ) : 0 ≤ term x y n := by
  have h := nonneg n x y
  unfold term cap
  positivity

theorem summable (x y : X) : Summable (term x y) := by
  refine Summable.of_nonneg_of_le (term_nonneg x y) ?_
    (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  intro n
  apply mul_le_of_le_one_right (by positivity)
  have h := nonneg n x y
  exact (div_le_one (by linarith : 0 < 1+length n x y)).mpr (by linarith)

theorem total_triangle (x y z : X) : total x z ≤ total x y + total y z := by
  unfold total
  rw [← (summable x y).tsum_add (summable y z)]
  refine Summable.tsum_le_tsum ?_ (summable x z) ((summable x y).add (summable y z))
  intro n
  simp only [term,← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((cap_mono (nonneg n x z) (triangle n x y z)).trans (cap_add (nonneg n x y) (nonneg n y z)))
    (by positivity)

theorem total_symm (x y : X) : total x y = total y x := by
  unfold total
  apply tsum_congr
  intro n
  unfold term
  rw [le_antisymm (symm_le n x y) (symm_le n y x)]

theorem total_pos {x y : X} (h : x ≠ y) : 0 < total x y := by
  have l := (dist_pos.mpr h).trans_le (lower 0 x y)
  have t : 0 < term x y 0 := by
    unfold term cap
    positivity
  exact (summable x y).tsum_pos (term_nonneg x y) 0 t

/-- Combine all scales into a finite distance. Each term is nonincreasing
under the map and at least one decreases for each distinct pair. -/
theorem total_strict (lip : LipschitzWith 1 u) (rate : LocalRate u) (x y : X) (ne : x ≠ y) :
    total (u x) (u y) < total x y := by
  obtain ⟨n,h⟩ := strong lip rate x y ne
  apply Summable.tsum_lt_tsum (i := n) _ _ (summable (u x) (u y)) (summable x y)
  · intro m
    exact mul_le_mul_of_nonneg_left (cap_mono (nonneg m _ _) (weak lip m x y)) (by positivity)
  · exact mul_lt_mul_of_pos_left (cap_strict (nonneg n _ _) h) (by positivity)

end Adapted

open Adapted in
/-- A nonexpanding self-map with local contraction bounds on a connected
metric space shrinks every distinct pair for one auxiliary metric. -/
theorem adapted_metric [PreconnectedSpace X] (u : X → X) (lip : LipschitzWith 1 u)
    (rate : LocalRate u) :
    ∃ m : MetricSpace X, ∀ x y, x ≠ y → @dist X m.toDist (u x) (u y) < @dist X m.toDist x y := by
  have hs := total_strict lip rate
  let m : MetricSpace X := {
    dist := total
    dist_self := by intro x; simp [total,term,Adapted.zero,cap]
    dist_comm := total_symm
    dist_triangle := total_triangle
    eq_of_dist_eq_zero := by
      intro x y h
      by_contra ne
      exact (total_pos ne).ne' h }
  exact ⟨m,hs⟩

end Surface
end
