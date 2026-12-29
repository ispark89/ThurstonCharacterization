/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.Complex.HasPrimitives
public import Foundations.RiemannSurfaces.Perron.HyperbolicLimit
public import Mathlib.Analysis.Complex.LocallyUniformLimit
@[expose] public section

open Topology TopologicalSpace Filter Set Metric Complex InnerProductSpace
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

def period : ℂ := 2 * Real.pi * I

lemma period_ne : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero

variable {f : ℂ → ℂ} {c : ℂ} {r : ℝ}

lemma offset_bound {v : ℂ} (p : 0 < r) (d : AnalyticOnNhd ℂ f (ball c r))
    (i : ∀ w ∈ ball c r, f w ≠ f c + v)
    (b : ∀ w ∈ ball c r, ‖deriv f w‖ ≤ 2 * ‖deriv f c‖) :
    r * ‖deriv f c‖ ≤ 24 * ‖v‖ := by
  let A := ‖deriv f c‖
  let g := fun w => f w - deriv f c * w
  have s : closedBall c (r/6) ⊆ ball c r := closedBall_subset_ball (by linarith)
  have dc : DifferentiableOn ℂ (deriv f) (ball c r) :=
    fun w hw => (d w hw).deriv.differentiableAt.differentiableWithinAt
  have a : MapsTo (deriv f) (ball c r) (closedBall (deriv f c) (3*A)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by unfold A; linarith [b w hw])
  have e (w) (hw : w ∈ closedBall c (r/6)) : ‖deriv g w‖ ≤ A/2 := by
    have u := (d w (s hw)).differentiableAt.hasDerivAt.sub ((hasDerivAt_id' w).const_mul (deriv f c))
    rw [show deriv g w = _ from u.deriv,mul_one,← dist_eq_norm]
    apply (Complex.dist_le_div_mul_dist_of_mapsTo_ball dc a (s hw)).trans
    calc
      _ ≤ 3*A/r * (r/6) := mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) (by unfold A; positivity)
      _ = _ := by field_simp; ring
  by_contra! bad
  apply min_boundary (g := fun w => f w - (f c + v)) (z := c) (r := r/6)
    (by positivity) ((d.differentiableOn.mono s).sub_const _)
  · exact fun w hw => sub_ne_zero.mpr (i w (s hw))
  intro w hw
  have l := (convex_closedBall c (r/6)).norm_image_sub_le_of_norm_deriv_le
    (f := g) (fun t ht => (d t (s ht)).differentiableAt.sub ((hasDerivAt_id' t).const_mul (deriv f c)).differentiableAt) e (mem_closedBall_self (by positivity)) (sphere_subset_closedBall hw)
  have k : ‖w-c‖ = r/6 := by rw [←dist_eq_norm]; exact hw
  rw [k] at l
  have u := norm_sub_le (f w - f c) (g w - g c)
  rw [show f w - f c - (g w - g c) = deriv f c * (w-c) by unfold g; ring,norm_mul,k] at u
  have vv := norm_add_le (f w - (f c + v)) v
  rw [show f w - (f c + v) + v = f w - f c by ring] at vv
  rw [show f c - (f c + v) = -v by ring,norm_neg]
  unfold A at l
  nlinarith

lemma bloch_omitted {K : ℝ} (kp : 0 ≤ K) (p : 0 < r) (d : AnalyticOnNhd ℂ f (closedBall c r))
    (i : ∀ z ∈ closedBall c r, ∃ v : ℂ, ‖v‖ ≤ K ∧ ∀ w ∈ closedBall c r, f w ≠ f z + v) :
    r * ‖deriv f c‖ ≤ 48 * K := by
  let W (z : ℂ) := (r - dist z c) * ‖deriv f z‖
  have cw : ContinuousOn W (closedBall c r) :=
    (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn.mul
      (fun z m => (d z m).deriv.continuousAt.norm.continuousWithinAt)
  have m := mem_closedBall_self (x := c) p.le
  obtain ⟨z,hz,b⟩ := (isCompact_closedBall c r).exists_isMaxOn ⟨c,m⟩ cw
  have a : r * ‖deriv f c‖ ≤ (r - dist z c) * ‖deriv f z‖ := by
    simpa only [W,dist_self,sub_zero] using (show W c ≤ W z from b m)
  by_cases t : dist z c < r
  · let R := (r - dist z c)/2
    have rp : 0 < R := by unfold R; linarith
    have l (w) (hw : w ∈ ball z R) : R ≤ r - dist w c := by
      have q := mem_ball.mp hw
      unfold R at *
      linarith [dist_triangle w z c]
    have s : ball z R ⊆ closedBall c r := fun w hw => mem_closedBall.mpr (by linarith [l w hw])
    have v : ∀ w ∈ ball z R, ‖deriv f w‖ ≤ 2 * ‖deriv f z‖ := by
      intro w hw
      apply le_of_mul_le_mul_left _ rp
      calc
        _ ≤ W w := mul_le_mul_of_nonneg_right (l w hw) (norm_nonneg _)
        _ ≤ W z := b (s hw)
        _ = _ := by unfold R W; ring
    obtain ⟨v₀,u₀,n⟩ := i z hz
    have u := offset_bound rp (d.mono s) (fun w h => n w (s h)) v
    unfold R at u
    linarith
  have e := le_antisymm (mem_closedBall.mp hz) (not_lt.mp t)
  rw [e,sub_self,zero_mul] at a
  exact a.trans (by positivity)

lemma period_bound (p : 0 < r) (d : AnalyticOnNhd ℂ f (ball c r))
    (i : InjOn (cexp ∘ f) (ball c r))
    (b : ∀ w ∈ ball c r, ‖deriv f w‖ ≤ 2 * ‖deriv f c‖) :
    r * ‖deriv f c‖ ≤ 24 * ‖period‖ := by
  apply offset_bound p d _ b
  intro w hw h
  have eq : (cexp ∘ f) w = (cexp ∘ f) c := (congrArg cexp h).trans (exp_periodic _)
  rw [i hw (mem_ball_self p) eq] at h
  exact period_ne (add_left_cancel (show f c + period = f c + 0 by rw [←h,add_zero]))

lemma bloch_bound (p : 0 < r) (d : AnalyticOnNhd ℂ f (closedBall c r))
    (i : InjOn (cexp ∘ f) (closedBall c r)) :
    r * ‖deriv f c‖ ≤ 48 * ‖period‖ := by
  apply bloch_omitted (norm_nonneg _) p d
  intro z hz
  refine ⟨period,le_rfl,?_⟩
  intro w hw h
  have eq : (cexp ∘ f) w = (cexp ∘ f) z := (congrArg cexp h).trans (exp_periodic _)
  rw [i hw hz eq] at h
  exact period_ne (add_left_cancel (show f z + period = f z + 0 by rw [←h,add_zero]))

lemma log_deriv_bound (p : 0 < r) (d : AnalyticOnNhd ℂ f (ball c (2*r)))
    (i : InjOn f (ball c (2*r))) (nz : ∀ w ∈ ball c (2*r), f w ≠ 0) :
    r * ‖deriv f c / f c‖ ≤ 48 * ‖period‖ := by
  have m := mem_ball_self (x := c) (show 0 < 2*r by positivity)
  let := (convex_ball c (2*r)).contractibleSpace ⟨c,m⟩
  obtain ⟨L,b,h⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (by unfold IsSimplyConnected; infer_instance) isOpen_ball d.continuousOn
    (by rintro ⟨w,hw,q⟩; exact nz w hw q)
  have a : AnalyticOnNhd ℂ L (ball c (2*r)) := by
    intro w hw
    apply Thurston.analyticAt_lift (g := cexp) _ analyticAt_cexp
      ((d w hw).congr (h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).symm)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hw),self_mem_nhdsWithin] with u hu n
      exact fun q => n (i hu hw ((h hu).symm.trans (q.trans (h hw))))
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu using b.continuousAt (isOpen_ball.mem_nhds hu)
  have e : deriv f c = f c * deriv L c := by
    rw [←(h.eventuallyEq_of_mem (isOpen_ball.mem_nhds m)).deriv_eq,
      show deriv (cexp ∘ L) c = _ from (a c m).differentiableAt.hasDerivAt.cexp.deriv,
      show cexp (L c) = f c from h m]
  rw [e,mul_div_cancel_left₀ _ (nz _ m)]
  have s : closedBall c r ⊆ ball c (2*r) := closedBall_subset_ball (by linarith)
  exact bloch_bound p (a.mono s) (fun _ x _ y q => i (s x) (s y)
    ((h (s x)).symm.trans (q.trans (h (s y)))))

lemma growth_from_log {K : ℝ} (p : 0 < r) (d : AnalyticOnNhd ℂ f (ball 0 r))
    (nz : ∀ z ∈ ball 0 r, f z ≠ 0) (b : ∀ z ∈ ball 0 r, ‖deriv f z / f z‖ ≤ K)
    {z : ℂ} (m : z ∈ ball (0:ℂ) r) :
    ‖f z‖ ≤ ‖f 0‖ * Real.exp (K*r) := by
  have a : DifferentiableOn ℂ (fun w => deriv f w / f w) (ball 0 r) :=
    fun w hw => ((d w hw).deriv.differentiableAt.div (d w hw).differentiableAt (nz w hw)).differentiableWithinAt
  obtain ⟨L,l⟩ := a.isExactOn_ball
  have h (w) (hw : w ∈ ball (0:ℂ) r) :
      HasDerivAt (fun t => f t * cexp (-L t)) 0 w := by
    convert (d w hw).differentiableAt.hasDerivAt.mul (l w hw).neg.cexp using 1
    field_simp [nz w hw]
    ring
  have u := mem_ball_self (x := (0:ℂ)) p
  have e := (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (h w hw).differentiableAt) (C := 0)
    (fun w hw => by rw [(h w hw).deriv,norm_zero]) u m
  rw [zero_mul] at e
  have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))
  have v := congrArg norm eq
  simp only [norm_mul,norm_exp,neg_re,Real.exp_neg] at v
  have q := (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (l w hw).differentiableAt) (C := K)
    (fun w hw => by rw [(l w hw).deriv]; exact b w hw) u m
  have y := re_le_norm (L z - L 0)
  rw [sub_re] at y
  rw [sub_zero] at q
  have kp := (norm_nonneg _).trans (b _ u)
  calc
    _ = ‖f 0‖ * Real.exp ((L z).re - (L 0).re) := by
      rw [Real.exp_sub]
      field_simp at v ⊢
      exact v
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (y.trans (q.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp m).le kp)))) (norm_nonneg _)

def distortion (r : ℝ) := 48 * ‖period‖ / (min r (1-r)/2) + 1/r

lemma disk_growth (d : AnalyticOnNhd ℂ f (ball 0 1)) (i : InjOn f (ball 0 1))
    (z : f 0 = 0) (p : 0 < r) (t : r < 1) {x : ℂ} (m : x ∈ ball (0:ℂ) r) :
    ‖f x‖ ≤ ‖deriv f 0‖ * Real.exp (distortion r * r) := by
  let g := dslope f 0
  have u := mem_ball_self (x := (0:ℂ)) zero_lt_one
  have a : AnalyticOnNhd ℂ g (ball 0 1) := fun w hw => (d w hw).dslope 0
  have e (w : ℂ) : w * g w = f w := by
    by_cases q : w = 0
    · simp [q,z]
    simp [g,dslope_of_ne _ q,slope_def_field,z]; field_simp
  have n (w) (hw : w ∈ ball (0:ℂ) 1) : g w ≠ 0 := by
    by_cases q : w = 0
    · rw [q,show g 0 = deriv f 0 from dslope_same _ _]
      exact Surface.SphereQuadratic.derivative_of_injective (d _ u) (isOpen_ball.mem_nhds u) i
    exact fun b => q (i hw u (by rw [←e w,b,mul_zero,z]))
  let h := fun w => deriv g w / g w
  have dh : AnalyticOnNhd ℂ h (ball 0 1) :=
    fun w hw => (a w hw).deriv.div (a w hw) (n w hw)
  have s : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball t
  have b (w) (hw : w ∈ sphere (0:ℂ) r) : ‖h w‖ ≤ distortion r := by
    let R := min r (1-r)/2
    have rp : 0 < R := by unfold R; exact half_pos (lt_min p (by linarith))
    have q : ‖w‖ = r := by simpa only [mem_sphere,dist_zero_right] using hw
    have nw : w ≠ 0 := norm_ne_zero_iff.mp (q.trans_ne p.ne')
    have sub : ball w (2*R) ⊆ ball (0:ℂ) 1 := by
      intro y hy
      have v := dist_triangle y w 0
      rw [dist_zero_right,dist_zero_right] at v
      rw [mem_ball] at hy
      apply mem_ball_zero_iff.mpr
      unfold R at hy
      linarith [min_le_right r (1-r)]
    have nz (y) (hy : y ∈ ball w (2*R)) : f y ≠ 0 := by
      intro k
      have v := i (sub hy) u (k.trans z.symm)
      rw [v,mem_ball,dist_zero_left,q] at hy
      unfold R at hy
      linarith [min_le_left r (1-r)]
    have l := log_deriv_bound rp (d.mono sub) (i.mono sub) nz
    have mw := s (sphere_subset_closedBall hw)
    have gd := n w mw
    have df : deriv f w = 1 * g w + w * deriv g w := by
      have v := ((hasDerivAt_id' w).mul (a w mw).differentiableAt.hasDerivAt).deriv
      rw [show ((fun y : ℂ => y) * g) = f from funext e] at v
      exact v
    have id : h w = deriv f w / f w - 1/w := by
      unfold h
      rw [df,←e w]
      field_simp
      ring
    rw [id]
    apply (norm_sub_le _ _).trans
    apply add_le_add ((le_div_iff₀' rp).mpr l)
    simp [q]
  have co : DiffContOnCl ℂ h (ball 0 r) :=
    ⟨dh.differentiableOn.mono (ball_subset_closedBall.trans s),
      by rw [closure_ball _ p.ne']; exact dh.continuousOn.mono s⟩
  have v := growth_from_log p (a.mono (ball_subset_closedBall.trans s))
    (fun w hw => n w (s (ball_subset_closedBall hw))) (K := distortion r)
    (fun w hw => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball co
      (by rw [frontier_ball _ p.ne']; exact b) (subset_closure hw)) m
  rw [←e x,norm_mul]
  rw [show g 0 = deriv f 0 from dslope_same _ _] at v
  exact (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp (s (ball_subset_closedBall m))).le).trans v
end Uniformization.Perron
