/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.MetricGeometry.Axis
public import Mathlib.Analysis.Convex.Function

@[expose] public section
/-! # Parallel axes in nonpositive curvature

The distance between synchronized axes is constant under the elementary
quasiconvexity condition implied by convexity of distance in a CAT(0)
space. The squared-distance comparison below is the projection argument
used in the equality analysis of flat strips. These lemmas do not assert
that a particular singular metric is CAT(0). -/
open Set Function Filter Topology
namespace MetricGeometry

/-- A periodic real function with convex sublevel sets is constant. -/
theorem constant_of_periodic_quasiconvex (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (per : ∀ t, f (t+c) = f t)
    (cv : ∀ s t u : ℝ, s ≤ u → u ≤ t → f u ≤ max (f s) (f t)) :
    ∀ s t, f s = f t := by
  have it (s : ℝ) (n : ℕ) : f (s+(n:ℝ)*c) = f s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show s+((n+1:ℕ):ℝ)*c = s+(n:ℝ)*c+c by push_cast; ring,per,ih]
  have ord (s t : ℝ) (st : s ≤ t) : f s = f t := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/c)
    have hn' := (div_lt_iff₀ hc).mp hn
    have le₁ : f t ≤ f s := by
      have e := cv s (s+(n:ℝ)*c) t st (by linarith)
      simpa only [it,max_self] using e
    have le₂ : f s ≤ f t := by
      have e := cv t (t+(n:ℝ)*c) (s+(n:ℝ)*c) (by linarith) (by linarith)
      simpa only [it,max_self] using e
    exact le_antisymm le₂ le₁
  intro s t
  rcases le_total s t with h|h
  · exact ord s t h
  · exact (ord t s h).symm

variable {Z : Type*} [MetricSpace Z]

/-- Two lines shifted by the same isometry have constant synchronous
distance as soon as that distance function is quasiconvex. -/
theorem parallel_axis_distance (T : Z → Z) (hT : Isometry T)
    (a b : ℝ → Z) {c : ℝ} (hc : 0 < c)
    (stepA : ∀ t, T (a t) = a (t+c)) (stepB : ∀ t, T (b t) = b (t+c))
    (cv : ∀ s t u : ℝ, s ≤ u → u ≤ t →
      dist (a u) (b u) ≤ max (dist (a s) (b s)) (dist (a t) (b t))) :
    ∀ s t, dist (a s) (b s) = dist (a t) (b t) := by
  apply constant_of_periodic_quasiconvex (fun t => dist (a t) (b t)) hc ?_ cv
  intro t
  rw [← stepA,← stepB,hT.dist_eq]

/-- The strong convexity inequality for squared distance along a metric
line implies the Pythagorean lower bound at any nearest point. This is
the CAT(0) projection calculation, with its exact hypotheses explicit. -/
theorem projection_pythagorean (a : ℝ → Z) (x : Z) (u t : ℝ)
    (closest : ∀ v, dist x (a u) ≤ dist x (a v))
    (cn : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      dist x (a (u+θ*(t-u)))^2 ≤
        (1-θ)*dist x (a u)^2 + θ*dist x (a t)^2 - θ*(1-θ)*(t-u)^2) :
    dist x (a u)^2 + (t-u)^2 ≤ dist x (a t)^2 := by
  have b (θ : ℝ) (hp : 0 < θ) (h1 : θ ≤ 1) :
      dist x (a u)^2+(1-θ)*(t-u)^2 ≤ dist x (a t)^2 := by
    have low := pow_le_pow_left₀ dist_nonneg (closest (u+θ*(t-u))) 2
    have high := cn θ hp.le h1
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [low,high]
  have cont : Continuous (fun θ : ℝ => dist x (a u)^2+(1-θ)*(t-u)^2) := by fun_prop
  have lim : Tendsto (fun θ : ℝ => dist x (a u)^2+(1-θ)*(t-u)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (dist x (a u)^2+(t-u)^2)) := by
    simpa only [sub_zero,one_mul] using cont.continuousAt (x := (0:ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ ht
  exact b θ ht.1 ht.2.le

/-- Once the two projection bounds and the CAT(0) quadrilateral inequality
are established, the two diagonal distances of a metric rectangle are
exactly Euclidean. This algebraic step yields the distance formula on
the boundary lines of a flat strip. -/
theorem rectangular_diagonal_equality {w x y z : Z} {d r : ℝ}
    (side₁ : dist w x = d) (side₂ : dist x y = r)
    (side₃ : dist y z = d) (side₄ : dist z w = r)
    (lower₁ : d^2+r^2 ≤ dist w y^2) (lower₂ : d^2+r^2 ≤ dist x z^2)
    (quad : dist w y^2+dist x z^2 ≤
      dist w x^2+dist x y^2+dist y z^2+dist z w^2) :
    dist w y^2 = d^2+r^2 ∧ dist x z^2 = d^2+r^2 := by
  rw [side₁,side₂,side₃,side₄] at quad
  constructor <;> linarith

end MetricGeometry
