/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Topology.EMetricSpace.ArcLength
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Tactic

@[expose] public section
/-! # Translation length and equality for a metric axis

These metric facts apply to any globally isometric real line, without a
curvature assumption on the ambient metric space. An axis on the completed
universal cover of a singular flat surface would supply the hypotheses.
-/
open Set Function
open scoped ENNReal
namespace MetricGeometry
variable {Z : Type*} [MetricSpace Z]

/-- All iterates of an isometry preserve distance. -/
theorem isometry_iterate (T : Z → Z) (hT : Isometry T) (n : ℕ) :
    Isometry (T^[n]) := by
  induction n with
  | zero => simpa using isometry_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact hT.comp ih

/-- Iterated displacement is bounded by the sum of one-step displacements. -/
theorem iterate_dist_le (T : Z → Z) (hT : Isometry T) (x : Z) (n : ℕ) :
    dist x ((T^[n]) x) ≤ (n:ℝ) * dist x (T x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have e : dist ((T^[n]) x) (T ((T^[n]) x)) = dist x (T x) := by
      rw [← Function.iterate_succ_apply' T n x, Function.iterate_succ_apply T n x]
      exact (isometry_iterate T hT n).dist_eq x (T x)
    calc
      _ ≤ dist x ((T^[n]) x) + dist ((T^[n]) x) (T ((T^[n]) x)) := dist_triangle _ _ _
      _ ≤ (n:ℝ) * dist x (T x) + dist x (T x) := add_le_add ih e.le
      _ = _ := by push_cast; ring

omit [MetricSpace Z] in
/-- A deck action shifting a real metric axis by c shifts its iterates by nc. -/
theorem axis_iterate (T : Z → Z) (a : ℝ → Z) (c : ℝ)
    (step : ∀ t, T (a t) = a (t+c)) (n : ℕ) (t : ℝ) :
    (T^[n]) (a t) = a (t+(n:ℝ)*c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,step]
    congr 1
    push_cast
    ring

/-- A globally minimizing real axis determines the lower bound on the
displacement of every point. This is the stable translation length argument. -/
theorem axis_displacement (T : Z → Z) (hT : Isometry T)
    (a : ℝ → Z) (ha : Isometry a) {c : ℝ} (hc : 0 ≤ c)
    (step : ∀ t, T (a t) = a (t+c)) (x : Z) :
    c ≤ dist x (T x) := by
  by_contra! h
  have bd (n : ℕ) : (n:ℝ)*c ≤ 2*dist (a 0) x + (n:ℝ)*dist x (T x) := by
    have d := dist_triangle4 (a 0) x ((T^[n]) x) ((T^[n]) (a 0))
    have e : dist (a 0) ((T^[n]) (a 0)) = (n:ℝ)*c := by
      rw [axis_iterate T a c step,ha.dist_eq,Real.dist_eq,zero_add,zero_sub,
        abs_neg,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hc)]
    rw [e,(isometry_iterate T hT n).dist_eq,dist_comm x (a 0)] at d
    linarith [iterate_dist_le T hT x n]
  obtain ⟨n,hn⟩ := exists_nat_gt (2*dist (a 0) x / (c-dist x (T x)))
  have hn' := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  nlinarith [bd n]

/-- The same lower bound holds for every positive iterate. -/
theorem axis_iterate_displacement (T : Z → Z) (hT : Isometry T)
    (a : ℝ → Z) (ha : Isometry a) {c : ℝ} (hc : 0 ≤ c)
    (step : ∀ t, T (a t) = a (t+c)) (x : Z) (n : ℕ) :
    (n:ℝ)*c ≤ dist x ((T^[n]) x) :=
  axis_displacement (T^[n]) (isometry_iterate T hT n) a ha
    (mul_nonneg (Nat.cast_nonneg _) hc) (axis_iterate T a c step n) x

/-- A length-minimizing orbit has exactly linear discrete distances. -/
theorem axis_equality_orbit (T : Z → Z) (hT : Isometry T)
    (a : ℝ → Z) (ha : Isometry a) {c : ℝ} (hc : 0 ≤ c)
    (step : ∀ t, T (a t) = a (t+c)) (x : Z)
    (eq : dist x (T x) = c) (n : ℕ) :
    dist x ((T^[n]) x) = (n:ℝ)*c :=
  le_antisymm (by simpa only [eq] using iterate_dist_le T hT x n)
    (axis_iterate_displacement T hT a ha hc step x n)

/-- The length of an arbitrary curve whose endpoints are related by the
deck transformation is at least the axis shift. Uses Mathlib's arcLength. -/
theorem axis_curve_length (T : Z → Z) (hT : Isometry T)
    (a : ℝ → Z) (ha : Isometry a) {c : ℝ} (hc : 0 ≤ c)
    (step : ∀ t, T (a t) = a (t+c)) {p : ℝ → Z} {s t : ℝ}
    (st : s ≤ t) (ends : p t = T (p s)) :
    ENNReal.ofReal c ≤ arcLength p s t := by
  have h := axis_displacement T hT a ha hc step (p s)
  rw [← ends] at h
  exact (ENNReal.ofReal_le_ofReal h).trans
    (by simpa only [edist_dist] using edist_le_arcLength p st)

/-- If the curve realizes the translation length, every subarc realizes
its endpoint distance. This conclusion does not require smoothness or
a constant-speed parametrization. -/
theorem axis_curve_equality (T : Z → Z) (hT : Isometry T)
    (a : ℝ → Z) (ha : Isometry a) {c : ℝ} (hc : 0 ≤ c)
    (step : ∀ t, T (a t) = a (t+c)) {p : ℝ → Z} {s t : ℝ}
    (ends : p t = T (p s))
    (eq : arcLength p s t = ENNReal.ofReal c) :
    ∀ u v : ℝ, s ≤ u → u ≤ v → v ≤ t →
      arcLength p u v = edist (p u) (p v) := by
  intro u v su uv vt
  have d : ENNReal.ofReal c ≤ edist (p s) (p t) := by
    rw [ends,edist_dist]
    exact ENNReal.ofReal_le_ofReal (axis_displacement T hT a ha hc step (p s))
  have split : arcLength p s u + arcLength p u v + arcLength p v t = ENNReal.ofReal c := by
    rw [arcLength_add_arcLength p su uv,arcLength_add_arcLength p (su.trans uv) vt,eq]
  have fin₁ : arcLength p s u ≠ ⊤ := by
    intro e
    rw [e,top_add,top_add] at split
    exact ENNReal.ofReal_ne_top split.symm
  have fin₂ : arcLength p u v ≠ ⊤ := by
    intro e
    rw [e,add_top,top_add] at split
    exact ENNReal.ofReal_ne_top split.symm
  have fin₃ : arcLength p v t ≠ ⊤ := by
    intro e
    rw [e,add_top] at split
    exact ENNReal.ofReal_ne_top split.symm
  have left := edist_le_arcLength p su
  have mid := edist_le_arcLength p uv
  have right := edist_le_arcLength p vt
  have bound := d.trans (edist_triangle4 (p s) (p u) (p v) (p t))
  have hsum : arcLength p s u + arcLength p u v + arcLength p v t ≤
      arcLength p s u + edist (p u) (p v) + arcLength p v t := by
    rw [split]
    exact bound.trans (add_le_add (add_le_add_left left _) right)
  have hsum' := (ENNReal.add_le_add_iff_right fin₃).mp hsum
  exact le_antisymm ((ENNReal.add_le_add_iff_left fin₁).mp hsum') mid

/-- A periodic 1-Lipschitz lift with the same positive shift as the
reference axis is itself a globally isometric axis. -/
theorem axis_of_periodic_nonexpanding (T : Z → Z) (hT : Isometry T)
    (a : ℝ → Z) (ha : Isometry a) {c : ℝ} (hc : 0 < c)
    (step : ∀ t, T (a t) = a (t+c)) (b : ℝ → Z)
    (bstep : ∀ t, T (b t) = b (t+c))
    (lip : ∀ s t, dist (b s) (b t) ≤ |s-t|) : Isometry b := by
  have ordered (s t : ℝ) (st : s ≤ t) : dist (b s) (b t) = t-s := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/c)
    have hnt := (div_lt_iff₀ hc).mp hn
    have order : t ≤ s+(n:ℝ)*c := by linarith
    have d := axis_iterate_displacement T hT a ha hc.le step (b s) n
    rw [axis_iterate T b c bstep] at d
    have tr := dist_triangle (b s) (b t) (b (s+(n:ℝ)*c))
    have lp := lip t (s+(n:ℝ)*c)
    rw [abs_of_nonpos (sub_nonpos.mpr order)] at lp
    refine le_antisymm ?_ (by linarith)
    simpa only [abs_of_nonpos (sub_nonpos.mpr st),neg_sub] using lip s t
  apply Isometry.of_dist_eq
  intro s t
  rw [Real.dist_eq]
  rcases le_total s t with h|h
  · rw [ordered s t h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  · rw [dist_comm,ordered t s h,abs_of_nonneg (sub_nonneg.mpr h)]

end MetricGeometry
