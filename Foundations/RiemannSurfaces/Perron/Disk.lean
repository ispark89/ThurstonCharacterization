/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Envelope
@[expose] public section

open Filter Topology Set Metric Complex InnerProductSpace Real
noncomputable section
namespace Uniformization.Perron
variable {c x z : ℂ} {R : ℝ} {f : ℂ → ℝ}
open scoped Classical
set_option maxHeartbeats 800000

def disk (c : ℂ) (R : ℝ) (f : ℂ → ℝ) (w : ℂ) :=
  if w ∈ ball c R then circleAverage (poissonKernel c w • f) c R else f w

lemma disk_out (h : x ∉ ball c R) : disk c R f x = f x := ite_eq_right h

lemma disk_harmonic (rp : 0 < R) (hf : ContinuousOn f (sphere c R)) :
    HarmonicOnNhd (disk c R f) (ball c R) := by
  let g (y : ℂ) : ℂ := f y
  have cg : ContinuousOn g (sphere c R) := continuous_ofReal.comp_continuousOn hf
  have ct : ContinuousOn (fun y => g (y+c)) (sphere 0 R) := by
    apply cg.comp (by fun_prop : ContinuousOn (fun y : ℂ => y+c) _)
    intro y hy
    simpa [mem_sphere, dist_eq_norm] using hy
  let F (w : ℂ) := circleAverage (fun y => herglotzRieszKernel c w y • g y) c R
  intro w hw
  have d : AnalyticAt ℂ F w := by
    have a := analyticOnNhd_circleAverage_herglotzRieszKernel_smul
      (ct.circleIntegrable rp.le) (w-c) (by
        simpa [mem_sphere, abs_of_pos rp, dist_eq_norm] using
          (show ‖w-c‖ ≠ R from (show ‖w-c‖ < R by simpa [mem_ball,dist_eq_norm] using hw).ne))
    have e : F = (fun v => circleAverage (fun y => herglotzRieszKernel 0 v y • g (y+c)) 0 R) ∘
        (fun v => v-c) := by
      funext v
      unfold F
      rw [← circleAverage_map_add_const]
      simp only [Function.comp_apply,herglotzRieszKernel_add_const]
    rw [e]
    exact AnalyticAt.comp (f := fun v => v-c) a (by fun_prop)
  apply (harmonicAt_congr_nhds _).mp d.harmonicAt_re
  filter_upwards [isOpen_ball.mem_nhds hw] with v hv
  have k := continuousOn_herglotzRieszKernel_sphere (c := c) (R := R) (w := v)
    (by rw [abs_of_pos rp, mem_sphere]; exact (mem_ball.mp hv).ne)
  rw [abs_of_pos rp] at k
  have q := reCLM.circleAverage_comp_comm ((k.smul cg).circleIntegrable rp.le)
  simpa [disk,hv,F,poissonKernel_eq_re_herglotzRieszKernel,Function.comp_def,
    Pi.smul_def,Pi.mul_def,smul_eq_mul,g] using q.symm

lemma disk_order {g : ℂ → ℝ} (rp : 0 < R) (hf : ContinuousOn f (sphere c R))
    (hg : ContinuousOn g (sphere c R)) (le : ∀ y ∈ sphere c R, f y ≤ g y)
    (hx : x ∈ closedBall c R) : disk c R f x ≤ disk c R g x := by
  by_cases h : x ∈ ball c R
  · have k := continuousOn_poissonKernel_sphere (c := c) (R := R) (w := x)
      (by rw [abs_of_pos rp, mem_sphere]; exact (mem_ball.mp h).ne)
    rw [abs_of_pos rp] at k
    simp only [disk,ite_eq_left h]
    apply circleAverage_mono ((k.smul hf).circleIntegrable rp.le) ((k.smul hg).circleIntegrable rp.le)
    rw [abs_of_pos rp]
    intro y hy
    apply mul_le_mul_of_nonneg_left (le y hy)
    rw [poissonKernel_def, ← dist_eq_norm, mem_sphere.mp hy, ← dist_eq_norm]
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (mem_ball.mp h).le _)) (sq_nonneg _)
  rw [disk_out h,disk_out h]
  exact le x (mem_sphere.mpr ((mem_closedBall.mp hx).antisymm (not_lt.mp h)))

lemma disk_fix (hf : HarmonicOnNhd f (closedBall c R)) :
    disk c R f = f := by
  funext w
  unfold disk
  split
  · exact hf.circleAverage_poissonKernel_smul ‹_›
  · rfl

/-- A harmonic peak barrier gives continuity for any solution respecting comparison. -/
lemma barrier {D B : Set ℂ} {u b : ℂ → ℝ} (hB : IsCompact B) (sub : B ⊆ D)
    (hf : ContinuousOn f B) (hx : x ∈ B) (eq : u x = f x)
    (hb : HarmonicOnNhd b D) (zero : b x = 0) (peak : ∀ y ∈ B, dist y x ^ 2 ≤ b y)
    (lower : ∀ l, HarmonicOnNhd l D → (∀ y ∈ B, l y ≤ f y) → ∀ y ∈ D, l y ≤ u y)
    (upper : ∀ l, HarmonicOnNhd l D → (∀ y ∈ B, f y ≤ l y) → ∀ y ∈ D, u y ≤ l y) :
    ContinuousWithinAt u D x := by
  rw [Metric.continuousWithinAt_iff]
  intro ε ep
  obtain ⟨δ,dp,near⟩ := Metric.continuousWithinAt_iff.mp (hf x hx) (ε/2) (by positivity)
  obtain ⟨M,bound⟩ := hB.exists_bound_of_continuousOn (hf.sub (continuousOn_const (c := f x)))
  let A := |M| / δ^2
  have ap : 0 ≤ A := by unfold A; positivity
  have est (y) (hy : y ∈ B) : |f y - f x| ≤ ε/2 + A*b y := by
    by_cases h : dist y x < δ
    · have q := near hy h
      rw [Real.dist_eq] at q
      exact q.le.trans (le_add_of_nonneg_right (mul_nonneg ap ((sq_nonneg _).trans (peak y hy))))
    have m : |f y - f x| ≤ |M| := (show |f y - f x| ≤ M from bound y hy).trans (le_abs_self _)
    have a : A * δ^2 = |M| := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ dp.le (le_of_not_gt h) 2).trans (peak y hy)) ap]
  have H : HarmonicOnNhd (A • b) D := hb.const_smul
  have C (t : ℝ) : HarmonicOnNhd (fun _ => t) D := fun _ _ => harmonicAt_const t
  have L := lower _ ((C (f x - ε/2)).sub H)
    (by intro y hy; simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; linarith [(abs_le.mp (est y hy)).1])
  have U := upper _ ((C (f x + ε/2)).add H)
    (by intro y hy; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; linarith [(abs_le.mp (est y hy)).2])
  obtain ⟨r,p,q⟩ := Metric.continuousWithinAt_iff.mp (H.continuousOn x (sub hx)) (ε/2) (by positivity)
  refine ⟨r,p,fun y hy yy => ?_⟩
  have t := q hy yy
  rw [Real.dist_eq,eq,abs_lt]
  simp only [Real.dist_eq,Pi.smul_apply,smul_eq_mul,zero,mul_zero,sub_zero] at t
  specialize L y hy
  specialize U y hy
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at L U
  constructor <;> linarith [(abs_lt.mp t).2]

open scoped ComplexConjugate
lemma disk_solution (rp : 0 < R) (hf : ContinuousOn f (sphere c R)) :
    HarmonicContOnCl (disk c R f) (ball c R) := by
  refine ⟨disk_harmonic rp hf, ?_⟩
  rw [closure_ball c rp.ne']
  intro w hw
  by_cases h : w ∈ ball c R
  · exact ((disk_harmonic rp hf).continuousOn.continuousAt
      (isOpen_ball.mem_nhds h)).continuousWithinAt
  have e := (mem_closedBall.mp hw).antisymm (not_lt.mp h)
  let F (y : ℂ) := (2:ℂ) * (R:ℂ)^2 - 2 * conj (w-c) * (y-c)
  have H : HarmonicOnNhd (fun y => (F y).re) (closedBall c R) :=
    fun y _ => (show AnalyticAt ℂ F y by unfold F; fun_prop).harmonicAt_re
  have iden (y) (hy : y ∈ sphere c R) : (F y).re = dist y w ^ 2 := by
    have a := congrArg (fun t : ℝ => t^2) (mem_sphere.mp hy)
    have b := congrArg (fun t : ℝ => t^2) e
    simp only [dist_eq_norm,Complex.sq_norm,normSq_apply] at a b ⊢
    simp only [F,sub_re,sub_im,mul_re,mul_im,
      conj_re,conj_im,ofReal_re,ofReal_im,pow_two, re_ofNat, im_ofNat] at a b ⊢
    nlinarith
  apply barrier (isCompact_sphere c R) sphere_subset_closedBall hf (mem_sphere.mpr e)
    (disk_out h) H (by rw [iden w (mem_sphere.mpr e),dist_self]; simp)
    (fun y hy => (iden y hy).ge)
  · intro l hl a y hy
    simpa only [disk_fix hl] using disk_order rp (hl.continuousOn.mono sphere_subset_closedBall) hf a hy
  · intro l hl a y hy
    simpa only [disk_fix hl] using disk_order rp hf (hl.continuousOn.mono sphere_subset_closedBall) a hy
