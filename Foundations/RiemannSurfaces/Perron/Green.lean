/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Dirichlet
@[expose] public section

open Filter Topology Set Metric Complex InnerProductSpace Real
noncomputable section
namespace Uniformization.Perron
variable {c x z : ℂ} {R : ℝ} {f : ℂ → ℝ}
open scoped Classical
set_option maxHeartbeats 280000
open scoped ComplexConjugate
variable {D K : Set ℂ} {u h : ℂ → ℝ}

def pole (c w : ℂ) := Real.log ‖w-c‖

lemma pole_harmonic {E : Set ℂ} (n : c ∉ E) : HarmonicOnNhd (pole c) E := by
  intro w hw
  exact (show AnalyticAt ℂ (fun z => z-c) w by fun_prop).harmonicAt_log_norm
    (sub_ne_zero.mpr (by rintro rfl; exact n hw))

structure IsGreen (D K : Set ℂ) (c : ℂ) (G : ℂ → ℝ) : Prop where
  harmonic : HarmonicOnNhd G (D \ {c})
  cont : ContinuousOn G (K \ {c})
  zero : ∀ y ∈ K \ D, G y = 0
  nonneg : ∀ y ∈ K \ {c}, 0 ≤ G y
  regularPart : ∃ v, HarmonicOnNhd v D ∧ ContinuousOn v K ∧ ∀ y ∈ K \ {c}, G y = v y - pole c y

theorem green (k : IsCompact K) (o : IsOpen D) (sub : D ⊆ K)
    (reg : Regular D K) (hc : c ∈ D) : ∃ G, IsGreen D K c G := by
  have b : c ∉ K \ D := fun h => h.2 hc
  obtain ⟨v,cv,dv,eq⟩ := dirichlet k o sub reg (pole_harmonic b).continuousOn
  have P : HarmonicOnNhd (pole c) (K \ {c}) := pole_harmonic (by simp)
  refine ⟨v - pole c, (dv.mono sdiff_subset).sub (P.mono (sdiff_subset_sdiff_left sub)),
    (cv.mono sdiff_subset).sub P.continuousOn, ?_, ?_, ⟨v,dv,cv,fun _ _ => rfl⟩⟩
  · intro y hy
    exact sub_eq_zero.mpr (eq hy)
  intro y hy
  change 0 ≤ v y - pole c y
  apply sub_nonneg.mpr
  obtain ⟨M,bm⟩ := k.exists_bound_of_continuousOn cv
  let r := Real.exp (-M)
  have rp : 0 < r := Real.exp_pos _
  have small (w) (hw : w ∈ K) (n : w ≠ c) (a : dist w c ≤ r) : pole c w ≤ v w := by
    have p := Real.log_le_log (dist_pos.mpr n) a
    rw [Real.log_exp,dist_eq_norm] at p
    exact p.trans (abs_le.mp (bm w hw)).1
  have yn : y ≠ c := hy.2
  by_cases a : dist y c ≤ r
  · exact small y hy.1 yn a
  have t : K \ ball c r ⊆ K \ {c} := by
    rintro w ⟨hw,n⟩
    refine ⟨hw,?_⟩
    rintro rfl
    exact n (mem_ball_self rp)
  have j : D \ closedBall c r ⊆ K \ ball c r :=
    sdiff_subset_sdiff sub ball_subset_closedBall
  have op : IsOpen (D \ closedBall c r) := o.sdiff isClosed_closedBall
  apply maximum (k.diff isOpen_ball) op j (P.continuousOn.mono t)
    (local_of_harmonic op (P.mono (j.trans t))) (cv.mono sdiff_subset)
    (dv.mono sdiff_subset) _ (show y ∈ K \ ball c r from ⟨hy.1,fun h => a (mem_ball.mp h).le⟩)
  intro w hw
  by_cases h : w ∈ D
  · exact small w hw.1.1 (t hw.1).2 (le_of_not_gt (fun q => hw.2 ⟨h,not_le.mpr q⟩))
  exact (eq ⟨hw.1.1,h⟩).ge

variable {G H : ℂ → ℝ}

lemma IsGreen.blowup (a : IsGreen D K c G) (o : IsOpen D) (sub : D ⊆ K)
    (hc : c ∈ D) : Tendsto G (𝓝[≠] c) atTop := by
  obtain ⟨v,_,cv,e⟩ := a.regularPart
  have b := Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE c)
  have t := (cv.continuousAt (mem_of_superset (o.mem_nhds hc) sub)).continuousWithinAt
    (s := ({c} : Set ℂ)ᶜ)
  apply Filter.tendsto_atTop.2
  intro m
  filter_upwards [b.eventually (eventually_le_atBot (v c - 1 - m)),
    t.eventually (lt_mem_nhds (by linarith : v c - 1 < v c)),
    mem_nhdsWithin_of_mem_nhds (o.mem_nhds hc),self_mem_nhdsWithin] with y hy h j n
  rw [e y ⟨sub j,n⟩]
  change pole c y ≤ v c - 1 - m at hy
  linarith

lemma IsGreen.pos (a : IsGreen D K c G) (o : IsOpen D) (sub : D ⊆ K)
    (hc : c ∈ D) (conn : IsPreconnected D) (hx : x ∈ D \ {c}) : 0 < G x := by
  let U := {y | y ∈ D ∧ (y = c ∨ 0 < G y)}
  let V := {y | y ∈ D \ {c} ∧ G y = 0}
  have od : IsOpen (D \ {c}) := o.sdiff isClosed_singleton
  have ou : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,h|h⟩
    · subst y
      have t := (a.blowup o sub hc).eventually (eventually_gt_atTop 0)
      rw [eventually_nhdsWithin_iff] at t
      filter_upwards [o.mem_nhds hc,t] with w hw hw'
      exact ⟨hw,or_iff_not_imp_left.mpr (fun n => hw' n)⟩
    by_cases n : y = c
    · subst y
      have t := (a.blowup o sub hc).eventually (eventually_gt_atTop 0)
      rw [eventually_nhdsWithin_iff] at t
      filter_upwards [o.mem_nhds hc,t] with w hw hw'
      exact ⟨hw,or_iff_not_imp_left.mpr (fun j => hw' j)⟩
    have t := a.harmonic.continuousOn.continuousAt (od.mem_nhds (show y ∈ D \ {c} from ⟨hy,n⟩))
    filter_upwards [o.mem_nhds hy,t.eventually (lt_mem_nhds h)] with w hw hw'
    exact ⟨hw,Or.inr hw'⟩
  have ov : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,e⟩
    obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp od y hy
    filter_upwards [ball_mem_nhds y (half_pos p)] with w hw
    have j := s (ball_subset_ball (by linarith : r/2 ≤ r) hw)
    refine ⟨j,le_antisymm ?_ (a.nonneg w ⟨sub j.1,j.2⟩)⟩
    by_contra! bad
    have q := harnack (u := fun _ => 0) (fun _ _ => harmonicAt_const _)
      (a.harmonic.mono s) p (show 0 < G w/4 by positivity)
      (fun t ht => a.nonneg t ⟨sub (s ht).1,(s ht).2⟩) (by linarith) hw
    linarith
  by_contra! n
  have cover : D ⊆ U ∪ V := by
    intro y hy
    by_cases m : y = c ∨ 0 < G y
    · exact Or.inl ⟨hy,m⟩
    push Not at m
    exact Or.inr ⟨⟨hy,m.1⟩,le_antisymm m.2 (a.nonneg y ⟨sub hy,m.1⟩)⟩
  obtain ⟨y,_,⟨_,h⟩,⟨_,j⟩,e⟩ := conn U V ou ov cover ⟨c,hc,hc,Or.inl rfl⟩
    ⟨x,hx.1,hx,le_antisymm n (a.nonneg x ⟨sub hx.1,hx.2⟩)⟩
  exact h.elim (fun t => j t) (fun t => t.ne' e)

theorem IsGreen.unique (a : IsGreen D K c G) (b : IsGreen D K c H)
    (k : IsCompact K) (o : IsOpen D) (sub : D ⊆ K) (hc : c ∈ D) :
    EqOn G H (K \ {c}) := by
  obtain ⟨v,dv,cv,ev⟩ := a.regularPart
  obtain ⟨w,dw,cw,ew⟩ := b.regularPart
  have bd (y) (hy : y ∈ K \ D) : v y = w y := by
    have j : y ∈ K \ {c} := ⟨hy.1, fun h => hy.2 ((show y = c from h).symm ▸ hc)⟩
    linarith [a.zero y hy,b.zero y hy,ev y j,ew y j]
  intro y hy
  rw [ev y hy,ew y hy,le_antisymm
    (maximum k o sub cv (local_of_harmonic o dv) cw dw (fun w h => (bd w h).le) hy.1)
    (maximum k o sub cw (local_of_harmonic o dw) cv dv (fun w h => (bd w h).ge) hy.1)]

/-- At every boundary point there is an open exterior disk tangent there. -/
def ExteriorDisk (D K : Set ℂ) : Prop :=
  ∀ x ∈ K \ D, ∃ a : ℂ, x ≠ a ∧ ∀ y ∈ K, dist x a ≤ dist y a

theorem ExteriorDisk.regular (ext : ExteriorDisk D K) (k : IsCompact K) :
    Regular D K := by
  intro x hx
  obtain ⟨a,n,t⟩ := ext x hx
  obtain ⟨B,b⟩ := k.exists_bound_of_continuousOn
    (show ContinuousOn (fun y => y-a) K by fun_prop)
  have nz (y) (hy : y ∈ K) : y-a ≠ 0 :=
    sub_ne_zero.mpr (dist_pos.mp ((dist_pos.mpr n).trans_le (t y hy)))
  let F (y : ℂ) := (y-x)/(y-a)
  have d : HarmonicOnNhd (fun y => (F y).re) K := by
    intro y hy
    exact (show AnalyticAt ℂ F y by unfold F; fun_prop (disch := exact nz y hy)).harmonicAt_re
  refine ⟨(2*B^2) • (fun y => (F y).re), d.const_smul, by simp [F], ?_⟩
  intro y hy
  have e := pow_le_pow_left₀ dist_nonneg (t y hy.1) 2
  rw [dist_eq_norm, dist_eq_norm, Complex.sq_norm, Complex.sq_norm] at e
  have q : dist y x ^ 2 ≤ (2 * normSq (y-a)) * (F y).re := by
    rw [dist_eq_norm,Complex.sq_norm]
    unfold F
    rw [Complex.div_re, ← add_div, ← mul_div_assoc]
    apply (le_div_iff₀ (normSq_pos.mpr (nz y hy.1))).mpr
    rw [mul_assoc, mul_left_comm, ← mul_assoc]
    have h : normSq (y-x) ≤ 2*((y-x).re*(y-a).re + (y-x).im*(y-a).im) := by
      simp only [normSq_apply,sub_re,sub_im] at e ⊢
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h (normSq_pos.mpr (nz y hy.1)).le]
  have p : 0 ≤ (F y).re := nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans q) (mul_pos (by norm_num) (normSq_pos.mpr (nz y hy.1)))
  have r := pow_le_pow_left₀ (norm_nonneg _) (b y hy.1) 2
  rw [Complex.sq_norm] at r
  exact q.trans (mul_le_mul_of_nonneg_right (by gcongr) p)

theorem ExteriorDisk.green (ext : ExteriorDisk D K) (k : IsCompact K) (o : IsOpen D)
    (sub : D ⊆ K) (hc : c ∈ D) : ∃ G, IsGreen D K c G :=
  Uniformization.Perron.green k o sub (ext.regular k) hc
