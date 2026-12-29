/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Representatives.AxisStraightening

@[expose] public section
open HyperbolicSurface.Representatives
/-! # Repeated crossings of a single lifted axis

A complete lift of a periodic curve has the same two ideal limits as
its axis. A distinct translate of a disjoint axis therefore places both
ends on the same side. A sign change then forces a second hit. -/

open Set Function Filter Topology Complex Bornology
open scoped Manifold ContDiff unitInterval ComplexConjugate OnePoint
noncomputable section
namespace Surface.Collar.Holonomy
open Bands Polar Curves

/-- In the strictly separated case the two endpoint heights have equal
nonzero sign. The identity is the strict reverse of `U.alternating`. -/
theorem U.same_strict_side {m : U} (hm : m.valid) (h : 1 < R m ^ 2) :
    0 < (m.act (-1)).im * (m.act 1).im := by
  have dn := U.den_ne_closed hm (show ‖(-1:ℂ)‖ ≤ 1 by simp)
  have dp := U.den_ne_closed hm (show ‖(1:ℂ)‖ ≤ 1 by simp)
  have E := U.real_im (m:=m) (x:=-1) (by simpa using dn)
  have F := U.real_im (m:=m) (x:=1) (by simpa using dp)
  norm_num at E F
  have e : 0 < ((m.act (-1)).im * (m.act 1).im) *
      (normSq (m.den (-1)) * normSq (m.den 1)) := by
    calc
      0 < (P m-Q m)*(P m+Q m) := by nlinarith [R_id hm]
      _ = ((m.act (-1)).im * normSq (m.den (-1))) *
          ((m.act 1).im * normSq (m.den 1)) := by rw [E,F]; ring
      _ = _ := by ring
  exact pos_of_mul_pos_left e (mul_nonneg (normSq_nonneg _) (normSq_nonneg _))

private theorem another_zero {F : ℝ → ℝ} (cf : Continuous F) {l r : ℝ}
    (lo : Tendsto F atBot (𝓝 l)) (hi : Tendsto F atTop (𝓝 r))
    (pl : 0 < l) (pr : 0 < r) {a : ℝ} (ha : F a < 0) {t : ℝ} (hit : F t = 0) :
    ∃ s : ℝ, s ≠ t ∧ F s = 0 := by
  have ne : a ≠ t := by
    intro e
    rw [e, hit] at ha
    exact lt_irrefl _ ha
  rcases ne.lt_or_gt with lt|gt
  · obtain ⟨b,hb,bp⟩ := ((eventually_lt_atBot a).and (lo.eventually (Ioi_mem_nhds pl))).exists
    obtain ⟨s,hs,fs⟩ := intermediate_value_Icc' hb.le cf.continuousOn
      (show 0 ∈ Icc (F a) (F b) from ⟨ha.le, le_of_lt bp⟩)
    exact ⟨s,(hs.2.trans_lt lt).ne,fs⟩
  · obtain ⟨b,hb,bp⟩ := ((eventually_gt_atTop a).and (hi.eventually (Ioi_mem_nhds pr))).exists
    obtain ⟨s,hs,fs⟩ := intermediate_value_Icc hb.le cf.continuousOn
      (show 0 ∈ Icc (F a) (F b) from ⟨ha.le, le_of_lt bp⟩)
    exact ⟨s,(gt.trans_le hs.1).ne',fs⟩

/-- A lift with diameter monodromy which crosses a nonalternating
deck translate of the diameter hits that very translate a second time.
In the stabilizer case we may use the next period. -/
theorem repeated_lift_hit {X : Type} [TopologicalSpace X] {p : ℂ → X}
    (cov : IsCoveringMap (disk.domRestrict p))
    {u : ℝ → disk} (cu : Continuous u) {L : ℝ} (pos : 0 < L) (period : Deck p (A L))
    (step : ∀ t : ℝ, (A L).act (u t) = u (t+1))
    {m : U} (deck : Deck p m) (bd : 1 ≤ R m ^ 2)
    {t : ℝ} (hit : (m.act (u t)).im = 0)
    (cross : ∃ a b : ℝ, (m.act (u a)).im < 0 ∧ 0 < (m.act (u b)).im) :
    ∃ s : ℝ, s ≠ t ∧ (m.act (u s)).im = 0 := by
  rcases bd.eq_or_lt with he|lt
  · obtain ⟨_,_,meet⟩ := meet_weak pos pos period period cov (show Bridge p p m from deck) he.ge
    obtain ⟨h,trans⟩ := translation_of_non_crossing_hit cov deck bd meet
    have hz : Bands.Y (m.act (u t)) = 0 := by simp [Bands.Y,hit]
    obtain ⟨r,eq⟩ := Y_zero (U.maps deck.1 (u t).property) hz
    have r0 : (u t).val = (Real.tanh (r-h):ℂ) := by
      have hh : m.act (u t) = m.act (Real.tanh (r-h):ℂ) := by
        rw [eq,trans,show h+(r-h) = r by ring]
      exact (act_inv deck.1 (u t).property).symm.trans
        ((congrArg m⁻¹.act hh).trans (act_inv deck.1 (tanh_inside _)))
    exact ⟨t+1,by linarith,by rw [← step t,r0,A_line,trans,ofReal_im]⟩
  · obtain ⟨limLo,limHi⟩ := diameter_lift_endpoints cu pos step
    let F (x : ℝ) := (m.act (u x)).im
    have cf : Continuous F := continuous_im.comp ((Deck.hol deck.1).continuousOn.comp_continuous
      (continuous_subtypeVal.comp cu) (fun t => (u t).property))
    have imcont {z : ℂ} (hz : ‖z‖ ≤ 1) : ContinuousAt (fun w => (m.act w).im) z := by
      have cm : ContinuousAt m.act z :=
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt.div
          ((continuous_const.mul continuous_id).add continuous_const).continuousAt
          (U.den_ne_closed deck.1 hz)
      exact continuous_im.continuousAt.comp cm
    have lo : Tendsto F atBot (𝓝 (m.act (-1)).im) :=
      (imcont (show ‖(-1:ℂ)‖ ≤ 1 by simp)).tendsto.comp limLo
    have hi : Tendsto F atTop (𝓝 (m.act 1).im) :=
      (imcont (show ‖(1:ℂ)‖ ≤ 1 by simp)).tendsto.comp limHi
    obtain ⟨a,b,ha,hb⟩ := cross
    rcases mul_pos_iff.mp (U.same_strict_side deck.1 lt) with ⟨pl,pr⟩|⟨nl,nr⟩
    · exact another_zero cf lo hi pl pr ha hit
    · obtain ⟨s,ne,eq⟩ := another_zero cf.neg lo.neg hi.neg (neg_pos.mpr nl)
        (neg_pos.mpr nr) (a:=b) (neg_lt_zero.mpr hb) (t:=t) (by simpa [F] using hit)
      exact ⟨s,ne,neg_eq_zero.mp eq⟩

end Surface.Collar.Holonomy
end
