/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothIsotopyExtension
public import Foundations.TeichmullerSpaces.Gardiner.AxialBaseline

/-!
# Joining a C¹ germ to the identity in a strip

Interpolate the real trace monotonically. On the real axis one may then
add a purely normal derivative without moving the trace at all. A cutoff
localizes this correction away from the two prescribed endpoint germs.
-/

@[expose] public section
open Set Metric Filter Topology Complex Surface.Weyl
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner
namespace MonotoneTail

private def trace (f : ℂ → ℂ) (x : ℝ) := (f x).re

private lemma trace_deriv {f : ℂ → ℂ} {x : ℝ} (h : ContDiffAt ℝ 1 f x) :
    HasDerivAt (trace f) ((fderiv ℝ f x) 1).re x := by
  have d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  exact reCLM.hasFDerivAt.comp_hasDerivAt x
    ((h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x d)

private lemma pos_iff {f : ℂ → ℂ} {x : ℂ} : ChartPositive f x ↔
    ContDiffAt ℝ 1 f x ∧ 0 < jac (fderiv ℝ f x) := by
  rw [jac_eq, sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rfl

private def adjust (f : ℂ → ℂ) (b : ℝ → ℝ) (z : ℂ) :=
  f z + (b z.re * z.im) • I

private lemma adjust_jac {f : ℂ → ℂ} {b : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hb : ContDiff ℝ 1 b) :
    jac (fderiv ℝ (adjust f b) x) =
      jac (fderiv ℝ f x) + b x * ((fderiv ℝ f x) 1).re := by
  have db := ((hb.comp reCLM.contDiff).differentiable one_ne_zero (x : ℂ)).hasFDerivAt
  have eq := ((hf.differentiableAt one_ne_zero).hasFDerivAt.add
    ((db.mul imCLM.hasFDerivAt).smul_const I)).fderiv
  change fderiv ℝ (adjust f b) x = _ at eq
  rw [eq]
  simp [jac,ContinuousLinearMap.smulRight_apply]
  ring

private lemma adjust_normal {f : ℂ → ℂ} {t : ℝ}
    (reg : ∀ x ∈ Icc t 1, ContDiffAt ℝ 1 f x)
    (inc : ∀ x ∈ Icc t 1, 0 < deriv (trace f) x)
    (lt : ChartPositive f t) (rt : ChartPositive f 1) :
    ∃ q : ℂ → ℂ, q =ᶠ[𝓝 (t : ℂ)] f ∧ q =ᶠ[𝓝 (1 : ℂ)] f ∧
      (∀ x ∈ Icc t 1, ChartPositive q x) ∧ ∀ x : ℝ, q x = f x := by
  let A (x : ℝ) := ((fderiv ℝ f x) 1).re
  let J (x : ℝ) := jac (fderiv ℝ f x)
  have apos (x : ℝ) (hx : x ∈ Icc t 1) : 0 < A x := by
    rw [show A x = deriv (trace f) x from (trace_deriv (reg _ hx)).deriv.symm]
    exact inc x hx
  have con : ContinuousOn (fun x => -J x / A x) (Icc t 1) := by
    intro x hx
    have cd := ((reg x hx).continuousAt_fderiv one_ne_zero).comp
      (f := Complex.ofReal) continuous_ofReal.continuousAt
    have a : ContinuousAt A x := continuous_re.continuousAt.comp
      (f := fun x : ℝ => fderiv ℝ f x 1) (cd.clm_apply continuousAt_const)
    have j : ContinuousAt J x := by
      unfold J jac
      exact continuous_im.continuousAt.comp
        (((cd.clm_apply continuousAt_const).star).mul (cd.clm_apply continuousAt_const))
    exact (j.neg.div a (apos x hx).ne').continuousWithinAt
  obtain ⟨M,bound⟩ := (isCompact_Icc.bddAbove_image con)
  let C : Set ℝ := {x | ChartPositive f x}
  have co : IsOpen C := isOpen_iff_mem_nhds.mpr fun x h =>
    continuous_ofReal.continuousAt.eventually (ChartPositive.eventually h)
  let D := Icc t 1 ∩ Cᶜ
  have dis : Disjoint ({t,1} : Set ℝ) D := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    rcases hx with rfl | h
    · exact hx'.2 lt
    · rw [mem_singleton_iff] at h
      exact hx'.2 (by simpa [h,C] using rt)
  obtain ⟨u,u0,u1,ur⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ)
    (n := 1) (isClosed_singleton.insert t) (isClosed_Icc.inter co.isClosed_compl) dis
  let B := max M 0 + 1
  let b (x : ℝ) := B * u x
  have hu : ContDiff ℝ 1 (⇑u) := contMDiff_iff_contDiff.mp u.contMDiff
  have hb : ContDiff ℝ 1 b := contDiff_const.mul hu
  have germ (x : ℂ) (hx : x.re ∈ ({t,1} : Set ℝ)) : adjust f b =ᶠ[𝓝 x] f := by
    have ev := continuous_re.continuousAt.eventually (u0.filter_mono (nhds_le_nhdsSet hx))
    filter_upwards [ev] with z hz
    simp [adjust,b,hz]
  refine ⟨adjust f b,germ _ (by simp),germ _ (by simp),?_,fun x => by simp [adjust]⟩
  intro x hx
  apply pos_iff.mpr
  have sd : ContDiff ℝ 1 (fun z : ℂ => (b z.re * z.im) • I) :=
    ((hb.comp reCLM.contDiff).mul imCLM.contDiff).smul contDiff_const
  refine ⟨(reg _ hx).add sd.contDiffAt,?_⟩
  rw [adjust_jac (reg x hx) hb]
  change 0 < J x + b x * A x
  by_cases h : x ∈ C
  · exact add_pos_of_pos_of_nonneg (pos_iff.mp h).2
      (mul_nonneg (mul_nonneg (by unfold B; positivity) (ur x).1) (apos x hx).le)
  · have eq := u1.self_of_nhdsSet x (show x ∈ D from ⟨hx,h⟩)
    have s : -J x / A x < B :=
      (bound (mem_image_of_mem _ hx)).trans_lt (by unfold B; linarith [le_max_left M 0])
    rw [show b x = B by simp [b,eq]]
    linarith [(div_lt_iff₀ (apos x hx)).mp s]

private lemma cutoff {t r : ℝ} (tr : t < r) :
    ∃ b : ℝ → ℝ, ContDiff ℝ 1 b ∧ Antitone b ∧ (∀ x, b x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝 t, b x = 1) ∧ ∀ x, r < x → b x = 0 := by
  obtain ⟨l,tl,lr⟩ := exists_between tr
  let b (x : ℝ) := Real.smoothTransition ((r-x)/(r-l))
  have cb : ContDiff ℝ 1 b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  refine ⟨b,cb,?_,fun x => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_,?_⟩
  · intro x y h
    exact Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_left h _) (sub_nonneg.mpr lr.le))
  · filter_upwards [gt_mem_nhds tl] with x hx
    apply Real.smoothTransition.one_of_one_le
    exact (one_le_div (sub_pos.mpr lr)).mpr (sub_le_sub_left hx.le _)
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) (sub_nonneg.mpr lr.le))

private def base (u : ℝ → ℝ) (z : ℂ) := (u z.re : ℂ) + (z.im : ℂ) * I

private def interp (f : ℂ → ℂ) (u b : ℝ → ℝ) (z : ℂ) :=
  base u z + b z.re • (f z - base u z)

private lemma interp_trace (f : ℂ → ℂ) (u b : ℝ → ℝ) :
    trace (interp f u b) = fun x => u x + b x * (trace f x - u x) := by
  funext x
  simp [interp,trace,base]

private lemma interp_deriv {f : ℂ → ℂ} {u b : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 1 f x)
    (hu : ContDiffAt ℝ 1 u x) (hb : ContDiff ℝ 1 b)
    (hu' : 0 < deriv u x) (hf' : 0 < ((fderiv ℝ f x) 1).re)
    (le : trace f x < u x) (bx : b x ∈ Icc (0 : ℝ) 1) (anti : Antitone b) :
    0 < deriv (trace (interp f u b)) x := by
  have du := (hu.differentiableAt one_ne_zero).hasDerivAt
  have db := (hb.differentiable one_ne_zero x).hasDerivAt
  have h := du.add (db.mul ((trace_deriv hf).sub du))
  rw [interp_trace]
  change 0 < deriv (u + b * (trace f - u)) x
  rw [h.deriv]
  have dh : 0 ≤ deriv b x * (trace f x - u x) :=
    mul_nonneg_of_nonpos_of_nonpos anti.deriv_nonpos (sub_nonpos.mpr le.le)
  have a := mul_nonneg (sub_nonneg.mpr bx.2) hu'.le
  by_cases hz : b x = 0
  · simp only [Pi.sub_apply,hz,zero_mul,add_zero] at dh ⊢
    linarith
  · have bpos := mul_pos (bx.1.lt_of_ne (Ne.symm hz)) hf'
    simp only [Pi.sub_apply]
    linarith

private lemma interpolate (L : ℂ → ℂ) {t δ : ℝ} (ht : t < 1) (pos : ChartPositive L t)
    (ha : (L t).re < 1) (hb : |(L t).im| < δ) (hc : 0 < (fderiv ℝ L t 1).re) :
    ∃ f : ℂ → ℂ, f =ᶠ[𝓝 (t : ℂ)] L ∧ f =ᶠ[𝓝 (1 : ℂ)] id ∧
      ∀ x ∈ Icc t 1, ContDiffAt ℝ 1 f x ∧ 0 < deriv (trace f) x ∧ |(f x).im| < δ := by
  obtain ⟨u,ut,u1,ureg⟩ := axial_baseline ha ht
  have lc : ContinuousAt (fun x : ℝ => L x) t :=
    pos.1.continuousAt.comp (f := ofReal) continuous_ofReal.continuousAt
  have dc := (pos.1.continuousAt_fderiv one_ne_zero).comp
    (f := ofReal) continuous_ofReal.continuousAt
  have ac : ContinuousAt (fun x : ℝ => (fderiv ℝ L x 1).re) t :=
    continuous_re.continuousAt.comp (f := fun x : ℝ => fderiv ℝ L x 1)
      (dc.clm_apply continuousAt_const)
  have tc : ContinuousAt (trace L) t :=
    continuous_re.continuousAt.comp (f := fun x : ℝ => L x) lc
  have ic : ContinuousAt (fun x : ℝ => |(L x).im|) t :=
    (continuous_im.continuousAt.comp (f := fun x : ℝ => L x) lc).abs
  have uc := (ureg t (left_mem_Icc.mpr ht.le)).1.continuousAt
  have near : ∀ᶠ x : ℝ in 𝓝 t, x < 1 ∧ ChartPositive L x ∧ trace L x < u x ∧
      |(L x).im| < δ ∧ 0 < (fderiv ℝ L x 1).re := by
    exact (gt_mem_nhds ht : ∀ᶠ x in 𝓝 t, x < 1).and
      ((continuous_ofReal.continuousAt.eventually pos.eventually).and
        ((tc.eventually_lt uc ut).and
          ((ic.eventually (gt_mem_nhds hb)).and (ac.eventually (lt_mem_nhds hc)))))
  obtain ⟨d,dp,hnear⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  let r := t + d
  have tr : t < r := lt_add_of_pos_right t dp
  have incl (x : ℝ) (tx : t ≤ x) (xr : x ≤ r) : x ∈ closedBall t d := by
    rw [mem_closedBall,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr tx)]
    exact sub_le_iff_le_add'.mpr xr
  have r1 := (hnear (incl r tr.le le_rfl)).1
  obtain ⟨b,bc,anti,br,b1,b0⟩ := cutoff tr
  let f := interp L u b
  have on (x : ℂ) (hx : r < x.re) : f x = base u x := by
    simp [f,interp,b0 _ hx]
  refine ⟨f,?_,?_,?_⟩
  · have he : ∀ᶠ z in 𝓝 (t : ℂ), b z.re = 1 :=
      (continuous_re.continuousAt (x := (t : ℂ))).eventually b1
    filter_upwards [he] with z hz
    simp [f,interp,hz]
  · have he : ∀ᶠ z in 𝓝 (1 : ℂ), r < z.re ∧ u z.re = z.re :=
      continuous_re.continuousAt.eventually
        (by rw [one_re]; exact (show ∀ᶠ x in 𝓝 (1 : ℝ), r < x from lt_mem_nhds r1).and u1)
    filter_upwards [he] with z hz
    rw [on z hz.1]
    exact (show base u z = z by rw [base,hz.2,Complex.re_add_im])
  intro x hx
  obtain ⟨hu,hu'⟩ := ureg x hx
  have smooth : ContDiffAt ℝ 1 (base u) (x : ℂ) :=
    (ofRealCLM.contDiff.contDiffAt.comp _ (hu.comp _ reCLM.contDiff.contDiffAt)).add
      (((ofRealCLM.contDiff.comp imCLM.contDiff).mul contDiff_const).contDiffAt)
  by_cases xr : x ≤ r
  · obtain ⟨_,pl,le,im,der⟩ := hnear (incl _ hx.1 xr)
    refine ⟨smooth.add (((bc.comp reCLM.contDiff).contDiffAt).smul (pl.1.sub smooth)),
      interp_deriv pl.1 hu bc hu' der le (br x) anti,?_⟩
    have he : (f x).im = b x * (L x).im := by simp [f,interp,base]
    rw [he,abs_mul,abs_of_nonneg (br x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (br x).2).trans_lt im
  · have gt := lt_of_not_ge xr
    have ev : f =ᶠ[𝓝 (x : ℂ)] base u := by
      filter_upwards [continuous_re.continuousAt.eventually
        (show ∀ᶠ y in 𝓝 (x : ℂ).re, r < y from lt_mem_nhds gt)] with z hz
      exact on z hz
    refine ⟨smooth.congr_of_eventuallyEq ev,?_,?_⟩
    · have e : trace f =ᶠ[𝓝 x] u := by
        filter_upwards [lt_mem_nhds gt] with y hy
        simp [trace,on (y : ℂ) hy,base]
      rw [e.deriv_eq]
      exact hu'
    · rw [ev.eq_of_nhds]
      simpa [base] using (abs_nonneg _).trans_lt hb

end MonotoneTail
open MonotoneTail

/-- Continue an oriented germ with increasing real coordinate through a
strip of prescribed height. The real trace remains strictly increasing and
the continuation agrees with the identity in a neighborhood of the far end. -/
theorem monotone_tail (L : ℂ → ℂ) {t δ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (pos : ChartPositive L t) (ha : (L t).re ∈ Ioo (0 : ℝ) 1) (hb : |(L t).im| < δ)
    (hc : 0 < (fderiv ℝ L t 1).re) :
    ∃ q : ℂ → ℂ, q =ᶠ[𝓝 (t : ℂ)] L ∧ q =ᶠ[𝓝 (1 : ℂ)] id ∧
      (∀ x ∈ Icc t 1, ChartPositive q x) ∧ InjOn (fun x : ℝ => q x) (Icc t 1) ∧
      ∀ x ∈ Ioo t 1, (q x).re ∈ Ioo (L t).re 1 ∧ |(q x).im| < δ := by
  obtain ⟨f,fl,fr,h⟩ := interpolate L ht.2 pos ha.2 hb hc
  obtain ⟨q,ql,qr,qp,eq⟩ := adjust_normal
    (fun x hx => (h x hx).1) (fun x hx => (h x hx).2.1)
    (pos.congr fl) ((chartPositive_id 1).congr fr)
  have mono : StrictMonoOn (trace f) (Icc t 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx => ?_) ?_
    · exact (trace_deriv (h x hx).1).continuousAt.continuousWithinAt
    · exact fun x hx => (h x (interior_subset hx)).2.1
  refine ⟨q,ql.trans fl,qr.trans fr,qp,?_,?_⟩
  · intro x hx y hy he
    apply mono.injOn hx hy
    exact congrArg Complex.re ((eq x).symm.trans (he.trans (eq y)))
  · intro x hx
    rw [eq]
    have xm := Ioo_subset_Icc_self hx
    have l := mono (left_mem_Icc.mpr ht.2.le) xm hx.1
    have r := mono xm (right_mem_Icc.mpr ht.2.le) hx.2
    rw [show trace f t = (L t).re from congrArg Complex.re fl.eq_of_nhds] at l
    rw [show trace f 1 = 1 by simp [trace,fr.eq_of_nhds]] at r
    exact ⟨⟨l,r⟩,(h x xm).2.2⟩

end Teichmuller.Gardiner
end
