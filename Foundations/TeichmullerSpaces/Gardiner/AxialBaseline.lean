/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
open Set Filter Topology Real
noncomputable section
namespace Teichmuller.Gardiner

/-- An increasing parameter starting past a prescribed value, agreeing with
the identity near the terminal point. -/
theorem axial_baseline {a t : ℝ} (ha : a < 1) (ht : t < 1) :
    ∃ u : ℝ → ℝ, a < u t ∧ u =ᶠ[𝓝 (1:ℝ)] id ∧
      ∀ x ∈ Icc t 1, ContDiffAt ℝ 1 u x ∧ 0 < deriv u x := by
  obtain ⟨c,lc,cu⟩ := exists_between (max_lt ha ht)
  obtain ⟨ac,tc⟩ := max_lt_iff.mp lc
  obtain ⟨d,cd,du⟩ := exists_between cu
  obtain ⟨b,db,bu⟩ := exists_between du
  let m := (d-c)/(1-t)
  have mp : 0 < m := div_pos (sub_pos.mpr cd) (sub_pos.mpr ht)
  have ml : m < 1 := (div_lt_one (sub_pos.mpr ht)).mpr (by linarith)
  let v (x : ℝ) := c + m * (x-t)
  let f (x : ℝ) := smoothTransition ((x-d)/(b-d))
  let u (x : ℝ) := v x + f x * (x - v x)
  have cv : ContDiff ℝ 1 v := contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have cf : ContDiff ℝ 1 f := smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have cu' : ContDiff ℝ 1 u := cv.add (cf.mul (contDiff_id.sub cv))
  have f0 (x : ℝ) (hx : x ≤ d) : f x = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) (sub_nonneg.mpr db.le))
  refine ⟨u,?_,?_,fun x hx => ⟨cu'.contDiffAt,?_⟩⟩
  · unfold u
    rw [f0 _ (tc.trans cd).le]
    simpa [v] using ac
  · filter_upwards [lt_mem_nhds bu] with x hx
    have fx : f x = 1 := smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr db)).mpr (by linarith))
    change v x + f x * (x - v x) = x
    rw [fx,one_mul,add_sub_cancel]
  · have dv : HasDerivAt v m x := by
      simpa only [mul_one] using ((((hasDerivAt_id' x).sub_const t).const_mul m).const_add c)
    have df := (cf.differentiable one_ne_zero x).hasDerivAt
    have du' := dv.add (df.mul ((hasDerivAt_id' x).sub dv))
    change 0 < deriv (v + f * ((fun y => y) - v)) x
    rw [du'.deriv]
    have term : 0 ≤ deriv f x * (x - v x) := by
      by_cases xd : x < d
      · have eq : f =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
          (gt_mem_nhds xd : ∀ᶠ y in 𝓝 x, y < d).mono fun y h => f0 _ h.le
        rw [eq.deriv_eq,deriv_const,zero_mul]
      have mono : Monotone f := fun y z yz => smoothTransition.monotone
        (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr db.le))
      have vx : v x ≤ d := by
        have m1 : m * (1-t) = d-c := div_mul_cancel₀ _ (sub_pos.mpr ht).ne'
        unfold v
        linarith [mul_le_mul_of_nonneg_left (show x-t ≤ 1-t by linarith [hx.2]) mp.le]
      exact mul_nonneg (df.nonneg_of_monotone mono) (sub_nonneg.mpr (vx.trans (not_lt.mp xd)))
    exact add_pos_of_pos_of_nonneg mp (add_nonneg term
      (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr ml.le)))

end Teichmuller.Gardiner
end
