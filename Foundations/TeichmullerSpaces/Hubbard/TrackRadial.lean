/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.TrackDisk

@[expose] public section
open Set Filter Topology Complex
noncomputable section
namespace Teichmuller.Hubbard.TrackDisk

variable {R C : ℝ} {m : Bool} {W : Type} [MetricSpace W]
  {E : C(↥(TrackDisk R m), W)}

theorem length_local {a b : W} (p : Path a b) {K : ℝ}
    (lip : ∀ u : unitInterval, ∀ᶠ v in 𝓝 u, u ≤ v →
      dist (p v) (p u) ≤ K * (v.val-u.val)) : p.length ≤ ENNReal.ofReal K := by
  have bound (u v : unitInterval) (uv : u ≤ v) :
      dist (p u) (p v) ≤ K * (v.val-u.val) := by
    let S := {t : unitInterval | dist (p u) (p t) ≤ K * (t.val-u.val)}
    have cl : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
    apply (cl.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt (by simp [S]) uv
    rintro t ⟨ht,_,tv⟩
    have n : NeBot (𝓝[>] t) := nhdsGT_neBot_of_exists_gt ⟨v,tv⟩
    obtain ⟨s,st,sv,hs⟩ := (eventually_mem_nhdsWithin.and
      (((show ∀ᶠ s in 𝓝 t, s < v from gt_mem_nhds tv).and (lip t)).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t))).exists
    have ts : t < s := st
    refine ⟨s,?_,ts,sv.le⟩
    change dist (p u) (p t) ≤ K * (t.val-u.val) at ht
    change dist (p u) (p s) ≤ K * (s.val-u.val)
    have le := hs ts.le
    rw [dist_comm] at le
    linarith [dist_triangle (p u) (p t) (p s)]
  simpa using path_upper p (F := fun t => K*t) zero_lt_one
    (fun u v uv => by simpa [mul_sub] using bound u v uv)
def density (m : Bool) (C : ℝ) (z : ℂ) : ℝ :=
  if m then C / Real.sqrt ‖z‖ else C

def Control (E : C(↥(TrackDisk R m), W)) (C : ℝ) : Prop :=
  ∀ z : ↥(TrackDisk R m), ∀ᶠ w in 𝓝 z,
    dist (E w) (E z) ≤ density m C z * dist w z

theorem density_nonneg (m : Bool) (cp : 0 ≤ C) (z : ℂ) : 0 ≤ density m C z := by
  unfold density; split <;> positivity

theorem density_cont (C : ℝ) : Continuous (fun z : ↥(TrackDisk R m) => density m C z) := by
  cases m
  · simp [density]; exact continuous_const
  · simp only [density,↓reduceIte]
    apply Continuous.div continuous_const (by fun_prop)
    intro z
    exact (Real.sqrt_pos_of_pos (norm_pos_iff.mpr (z.property.2 rfl))).ne'

theorem density_scale {u : ℝ} (hu : u ∈ Ioc 0 1) (cp : 0 ≤ C) (z : ℂ) :
    density m C (u^2 • z) * u ≤ density m C z := by
  have up := hu.1
  cases m
  · simpa [density] using mul_le_of_le_one_right cp hu.2
  simp only [density,↓reduceIte,norm_smul_of_nonneg (sq_nonneg u),
    Real.sqrt_mul (sq_nonneg u),Real.sqrt_sq up.le]
  rw [mul_comm u,← div_div,div_mul_cancel₀ _ up.ne']

def scale {u : ℝ} (hu : u ∈ Ioc 0 1) (x : ↥(TrackDisk R m)) : ↥(TrackDisk R m) :=
  ⟨u^2 • (x:ℂ),by
    have up := hu.1
    refine ⟨?_,fun e => smul_ne_zero (by positivity) (x.property.2 e)⟩
    rw [norm_smul_of_nonneg (sq_nonneg u)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [hu.2] : u^2 ≤ 1)).trans_lt
      x.property.1⟩

def shrink {u : ℝ} (hu : u ∈ Ioc 0 1) : C(↥(TrackDisk R m), ↥(TrackDisk R m)) where
  toFun := scale hu
  continuous_toFun := by unfold scale; fun_prop

def ratio (u : ℝ) (t : unitInterval) := 1-t.val+t.val*u

theorem ratio_mem {u : ℝ} (hu : u ∈ Ioc 0 1) (t : unitInterval) : ratio u t ∈ Ioc 0 1 := by
  unfold ratio
  constructor <;> nlinarith [hu.1,hu.2,t.property.1,t.property.2]

def radial {u : ℝ} (hu : u ∈ Ioc 0 1) :
    (ContinuousMap.id ↥(TrackDisk R m)).Homotopy (shrink hu) where
  toFun t := scale (ratio_mem hu t.1) t.2
  continuous_toFun := by unfold scale ratio; fun_prop
  map_zero_left x := by ext1; simp [scale,ratio]
  map_one_left x := by ext1; simp [scale,ratio,shrink]

theorem radial_bound {u : ℝ} (hu : u ∈ Ioc 0 1) (cp : 0 ≤ C) (lip : Control E C)
    (x : ↥(TrackDisk R m)) :
    (((radial hu).evalAt x).map E.continuous).length ≤
      ENNReal.ofReal (2*C*(R + Real.sqrt R)) := by
  have xt := x.property.1
  have xp := norm_nonneg (x:ℂ)
  have bd : density m C (x:ℂ) * ‖(x:ℂ)‖ ≤ C*(R + Real.sqrt R) := by
    cases m
    · simp only [density,Bool.false_eq_true,↓reduceIte]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg R]) cp
    have nz := Real.sqrt_pos_of_pos (norm_pos_iff.mpr (x.property.2 rfl))
    simp only [density,↓reduceIte]
    calc
      _ = C * Real.sqrt ‖(x:ℂ)‖ := by
        field_simp; rw [Real.sq_sqrt xp]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_le_sqrt xt.le]) cp
  apply length_local
  intro s
  let P := (radial hu).evalAt x
  filter_upwards [P.continuous.continuousAt.eventually (lip (P s))] with t e st
  have st' : s.val ≤ t.val := st
  have ps := ratio_mem hu s
  have pt := ratio_mem hu t
  have diff : 0 ≤ ratio u s - ratio u t ∧ ratio u s - ratio u t ≤ t.val-s.val := by
    unfold ratio
    constructor <;> nlinarith [hu.1,hu.2]
  have dd : dist (P t) (P s) ≤ (2 * (t.val-s.val) * ratio u s) * ‖(x:ℂ)‖ := by
    rw [dist_comm]
    change dist (ratio u s ^ 2 • (x:ℂ)) (ratio u t ^ 2 • (x:ℂ)) ≤ _
    rw [dist_eq_norm,← sub_smul,norm_smul_of_nonneg (by nlinarith [diff.1,pt.1] :
      0 ≤ ratio u s ^ 2 - ratio u t ^ 2)]
    exact mul_le_mul_of_nonneg_right (by
      nlinarith [mul_le_mul_of_nonneg_right diff.2 ps.1.le,sq_nonneg (ratio u s - ratio u t)]) xp
  apply le_trans e
  have den := density_nonneg m cp (P s)
  refine (mul_le_mul_of_nonneg_left dd den).trans ?_
  have sm : density m C (P s) * ratio u s ≤ density m C x := density_scale ps cp x
  calc
    _ = 2 * (density m C (P s) * ratio u s * ‖(x:ℂ)‖) * (t.val-s.val) := by ring
    _ ≤ _ := by
      rw [mul_assoc (2:ℝ) C]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right sm xp).trans bd) (by norm_num))
        (sub_nonneg.mpr st')
end Teichmuller.Hubbard.TrackDisk
