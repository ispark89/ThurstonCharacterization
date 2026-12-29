/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import TeichmullerSpace.JordanPuncture

@[expose] public section
/-! # Moving finitely many points in a connected planar domain -/

open Set Topology Metric
open scoped NNReal
namespace Thurston.Jordan

/-- A Lipschitz tent supported in a ball moves its centre to any point of
the open ball. The displacement has Lipschitz constant strictly below one. -/
theorem move_in_ball {x y : ℂ} {R : ℝ} (hy : y ∈ ball x R) :
    ∃ e : ℂ ≃ₜ ℂ, e x = y ∧ ∀ z ∉ ball x R, e z = z := by
  have hy' : ‖y - x‖ < R := by rwa [← dist_eq_norm]
  have hr := (norm_nonneg _).trans_lt hy'
  let v := R⁻¹ • (y - x)
  let b (z : ℂ) := max (R - dist z x) 0
  let f (z : ℂ) := z + b z • v
  have lip : LipschitzWith 1 b := by
    apply LipschitzWith.max_const
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Real.dist_eq, sub_sub_sub_cancel_left, NNReal.coe_one, one_mul]
    exact (abs_dist_sub_le w z x).trans_eq (dist_comm w z)
  have near : ApproximatesLinearOn f
      ((ContinuousLinearEquiv.refl ℝ ℂ) : ℂ →L[ℝ] ℂ) univ ‖v‖₊ := by
    intro z _ w _
    have a := lip.dist_le_mul z w
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at a
    change ‖z + b z • v - (w + b w • v) - (z - w)‖ ≤ ‖v‖ * ‖z - w‖
    rw [add_sub_add_comm, add_sub_cancel_left, ← sub_smul, norm_smul,
      Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left a (norm_nonneg _)
  have small : ‖v‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, coe_nnNorm]
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_lt_iff₀ hr, mul_one]
    exact hy'
  refine ⟨near.toHomeomorph f (Or.inr ?_), ?_, ?_⟩
  · simpa using small
  · change f x = y
    simp [f, b, v, max_eq_left hr.le, hr.ne']
  · intro z hz
    have h : R ≤ dist z x := le_of_not_gt hz
    change f z = z
    simp [f, b, max_eq_right (sub_nonpos.mpr h)]

/-- The homeomorphisms fixing the complement of a connected open set
act transitively on that set. -/
theorem move_point {U : Set ℂ} (ho : IsOpen U) (h : IsPreconnected U)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ e : ℂ ≃ₜ ℂ, (∀ z ∉ U, e z = z) ∧ e x = y := by
  let A := {w ∈ U | ∃ e : ℂ ≃ₜ ℂ, (∀ z ∉ U, e z = z) ∧ e x = w}
  have ax : x ∈ A := ⟨hx, Homeomorph.refl _, fun _ _ => rfl, rfl⟩
  have local_eq (w : ℂ) (hw : w ∈ U) :
      ∀ᶠ z in 𝓝 w, z ∈ U ∧ (z ∈ A ↔ w ∈ A) := by
    obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp ho w hw
    filter_upwards [Metric.ball_mem_nhds w hr] with z hz
    obtain ⟨g, gw, fix⟩ := move_in_ball hz
    have fg (u : ℂ) (hu : u ∉ U) := fix u (fun a => hu (sub a))
    refine ⟨sub hz, ?_, ?_⟩
    · rintro ⟨_, e, he, eq⟩
      refine ⟨hw, e.trans g.symm, ?_, ?_⟩
      · intro u hu
        rw [Homeomorph.trans_apply, he u hu, g.symm_apply_eq, fg u hu]
      · rw [Homeomorph.trans_apply, eq, g.symm_apply_eq, gw]
    · rintro ⟨_, e, he, eq⟩
      refine ⟨sub hz, e.trans g, ?_, ?_⟩
      · intro u hu
        rw [Homeomorph.trans_apply, he u hu, fg u hu]
      · rw [Homeomorph.trans_apply, eq, gw]
  have oa : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact (local_eq w hw.1).mono fun _ hz => hz.2.mpr hw
  have ob : IsOpen (U \ A) := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact (local_eq w hw.1).mono fun _ hz => ⟨hz.1, mt hz.2.mp hw.2⟩
  have all : U ⊆ A := h.subset_left_of_subset_union oa ob disjoint_sdiff_right
    (by rw [union_sdiff_self]; exact subset_union_right) ⟨x, hx, ax⟩
  exact (all hy).2

/-- Push all points of K beyond radius r while fixing C pointwise.
Once points have been moved, puncture the moving domain at their new
locations to keep them fixed in each subsequent step. -/
theorem move_out
    {C : Set ℂ} (hc : IsCompact C) (hconn : IsPreconnected Cᶜ)
    {K : Set ℂ} (hk : K.Finite) (dis : Disjoint K C) {r : ℝ} :
    ∃ e : ℂ ≃ₜ ℂ, (∀ z ∈ C, e z = z) ∧ ∀ z ∈ K, r < ‖e z‖ := by
  induction K, hk using Set.Finite.induction_on with
  | empty => exact ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ h => h.elim⟩
  | @insert a K ha hk ih =>
    obtain ⟨ac, dk⟩ := Set.disjoint_insert_left.mp dis
    obtain ⟨e, fix, moved⟩ := ih dk
    let U := Cᶜ \ (e '' K)
    have op := hc.isClosed.isOpen_compl
    have fin := hk.image e
    have ho : IsOpen U := op.sdiff fin.isClosed
    have hcon : IsPreconnected U := delete_finite op hconn fin
    have ea : e a ∈ U :=
      ⟨fun h => ac (e.injective (fix _ h) ▸ h), mt e.injective.mem_set_image.mp ha⟩
    obtain ⟨L, hL⟩ := (hc.union fin.isCompact).isBounded.exists_norm_le
    obtain ⟨y, ny⟩ := exists_norm_eq ℂ (show 0 ≤ max (max L r) 0 + 1 by
      linarith [le_max_right (max L r) 0])
    have large : max L r < ‖y‖ := by
      rw [ny]
      linarith [le_max_left (max L r) 0]
    have ly := (le_max_left L r).trans_lt large
    have yu : y ∈ U :=
      ⟨fun h => ly.not_ge (hL y (Or.inl h)), fun h => ly.not_ge (hL y (Or.inr h))⟩
    obtain ⟨g, gg, gy⟩ := move_point ho hcon ea yu
    refine ⟨e.trans g, ?_, ?_⟩
    · intro z hz
      rw [Homeomorph.trans_apply, fix z hz, gg z (fun h => h.1 hz)]
    · intro z hz
      rw [Homeomorph.trans_apply]
      rcases hz with rfl | h
      · rw [gy]
        exact (le_max_right L r).trans_lt large
      · rw [gg _ (fun s => s.2 (Set.mem_image_of_mem _ h))]
        exact moved z h

end Thurston.Jordan
