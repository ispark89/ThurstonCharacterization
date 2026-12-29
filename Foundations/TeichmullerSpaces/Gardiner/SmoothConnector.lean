/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothGerms
public import Foundations.TeichmullerSpaces.Gardiner.MonotoneTail

@[expose] public section

/-! # A smooth embedded connector across a topological rectangle

Push the tip of a short smooth segment from the left end into a narrow
smooth strip at the right end. In the original rectangle coordinates,
maximize the horizontal position minus a small positive multiple of time.
The maximizing point lies strictly to the right of all earlier points, and
the horizontal derivative there is positive. The remainder of the arc can
therefore be drawn as a graph without meeting the first part.
-/

open Set Filter Function Topology Metric
noncomputable section
namespace Teichmuller.Gardiner

private theorem smooth_move_along {a b : ℝ} {p : ℝ → ℂ} {U : Set ℂ}
    (op : IsOpen U) (path : ∀ t ∈ Ioo a b, p t ∈ U ∧ ContinuousAt p t)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, ChartPositive g z) ∧ (∀ z ∉ U, g z = z) ∧ g (p s) = p t := by
  let R (x y : ℝ) := ∃ g : ℂ ≃ₜ ℂ, PositiveC1 g ∧ (∀ z ∉ U, g z = z) ∧ g (p x) = p y
  have h : R s t := by
    refine isPreconnected_Ioo.induction₂' R ?_ ?_ hs ht
    · intro x hx
      obtain ⟨V,hv,mv⟩ := smooth_point_motion_on op (path _ hx).1
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((path _ hx).2.preimage_mem_nhds hv)] with y hy
      exact ⟨mv _ (mem_of_mem_nhds hv) _ hy,mv _ hy _ (mem_of_mem_nhds hv)⟩
    · rintro x y z _ _ _ ⟨g,cg,og,eg⟩ ⟨h,ch,oh,eh⟩
      exact ⟨g.trans h,cg.trans ch,
        fun w hw => by rw [Homeomorph.trans_apply,og _ hw,oh _ hw],
        by rw [Homeomorph.trans_apply,eg,eh]⟩
  obtain ⟨g,cg,off,move⟩ := h
  exact ⟨g,fun z => cg z,off,move⟩

private theorem record_cut {u : ℝ → ℝ} {a δ : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hd : δ ∈ Ioo (0:ℝ) 1) (cu : ContinuousOn u (Icc 0 a))
    (u0 : u 0 = 0) (u1 : u a = 1 - δ/4) :
    ∃ t ∈ Ioc 0 a, 1 - δ < u t ∧ (∀ s ∈ Ico 0 t, u s < u t) ∧
      ∀ d, HasDerivAt u d t → 0 < d := by
  let m := δ/4
  have mp : 0 < m := by unfold m; linarith [hd.1]
  let f (x : ℝ) := u x - m * x
  have cf : ContinuousOn f (Icc 0 a) :=
    cu.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨t,ht,great⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ha.1.le) cf
  have estimate (s : ℝ) (hs : s ∈ Icc 0 a) : u s - m * s ≤ u t - m * t := great hs
  have close : 1 - δ < u t := by
    have e := estimate a ⟨ha.1.le,le_rfl⟩
    rw [u1] at e
    have l := mul_lt_mul_of_pos_left ha.2 mp
    have r := mul_nonneg mp.le ht.1
    unfold m at e l r
    linarith [hd.1]
  have tp : 0 < t := ht.1.lt_of_ne (by
    rintro eq
    rw [← eq,u0] at close
    linarith [hd.2])
  refine ⟨t,⟨tp,ht.2⟩,close,fun s hs => ?_,fun d deriv => ?_⟩
  · linarith [estimate s ⟨hs.1,hs.2.le.trans ht.2⟩,mul_lt_mul_of_pos_left hs.2 mp]
  · refine mp.trans_le (ge_of_tendsto
      (deriv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)) ?_)
    filter_upwards [Ioo_mem_nhdsLT tp] with s hs
    rw [slope_def_field,le_div_iff_of_neg (sub_neg.mpr hs.2)]
    linarith [estimate s ⟨hs.1.le,hs.2.le.trans ht.2⟩]

private theorem horizontal_derivative {L : ℂ → ℂ} {t : ℝ} (h : ChartPositive L (t:ℂ)) :
    HasDerivAt (fun s : ℝ => (L (s:ℂ)).re) (fderiv ℝ L t 1).re t := by
  have inc : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((h.1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t inc)

private def strip (δ : ℝ) : Set ℂ := {w | w.re ∈ Ioo (0:ℝ) 1 ∧ |w.im| < δ}

private theorem transport_prefix (e : OpenPartialHomeomorph ℂ ℂ)
    (sub : {w : ℂ | w.re ∈ Icc (0:ℝ) 1 ∧ |w.im| ≤ 1} ⊆ e.source)
    {a δ : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hd : δ ∈ Ioo (0:ℝ) 1)
    (pos : ∀ x ∈ Icc (0:ℝ) a, ChartPositive e x) :
    ∃ L : ℂ → ℂ, L =ᶠ[𝓝 (0:ℂ)] id ∧ L a = ((1 - δ/4 : ℝ) : ℂ) ∧
      (∀ x ∈ Ioc (0:ℝ) a, L x ∈ strip δ) ∧
      (∀ x ∈ Icc (0:ℝ) a, L x ∈ e.source ∧ ContinuousAt L (x:ℂ) ∧ ChartPositive (e ∘ L) x) ∧
      InjOn (fun x : ℝ => L x) (Icc 0 a) := by
  let U : Set ℂ := {w | w.re ∈ Ioo (a/2) 1 ∧ |w.im| < δ}
  have op : IsOpen U := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)
  have inStrip : U ⊆ strip δ := fun _ h =>
    ⟨⟨(half_pos ha.1).trans h.1.1,h.1.2⟩,h.2⟩
  have domain : strip δ ⊆ e.source :=
    fun _ h => sub ⟨⟨h.1.1.le,h.1.2.le⟩,h.2.le.trans hd.2.le⟩
  have openIm := e.isOpen_image_of_subset_source op (inStrip.trans domain)
  have mem (x : ℝ) (hx : x ∈ Ioo (a/2) 1) : (x:ℂ) ∈ U := by
    exact ⟨by simpa using hx,by simpa using hd.1⟩
  have path (x : ℝ) (hx : x ∈ Ioo (a/2) 1) :
      e x ∈ e '' U ∧ ContinuousAt (fun s : ℝ => e s) x :=
    ⟨mem_image_of_mem _ (mem x hx),
      (e.continuousAt (domain (inStrip (mem x hx)))).comp Complex.continuous_ofReal.continuousAt⟩
  obtain ⟨g,pg,off,move⟩ := smooth_move_along openIm path
    (show a ∈ Ioo (a/2) 1 from ⟨half_lt_self ha.1,ha.2⟩)
    (show 1 - δ/4 ∈ Ioo (a/2) 1 from ⟨by linarith [ha.2,hd.2],by linarith [hd.1]⟩)
  let L := e.symm ∘ g ∘ e
  have fixed (w : ℂ) (hw : w ∈ e.source) (out : w ∉ U) : L w = w := by
    have miss : e w ∉ e '' U := by
      rintro ⟨y,hy,h⟩
      exact out (e.injOn (domain (inStrip hy)) hw h ▸ hy)
    simp only [L,comp_apply,off _ miss,e.left_inv hw]
  have src (x : ℝ) (hx : x ∈ Icc 0 a) : (x:ℂ) ∈ e.source := by
    refine sub ⟨?_,by simp⟩
    simpa using (show x ∈ Icc (0:ℝ) 1 from ⟨hx.1,hx.2.trans ha.2.le⟩)
  have zero : L =ᶠ[𝓝 (0:ℂ)] id := by
    have m : (0:ℂ) ∈ e.source := sub (by simp)
    have near : ∀ᶠ z : ℂ in 𝓝 (0:ℂ), z.re < a/2 :=
      Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos ha.1))
    filter_upwards [near,e.open_source.eventually_mem m] with w hw hs
    exact fixed _ hs (fun h => hw.not_gt h.1.1)
  have interior (x : ℝ) (hx : x ∈ Ioc 0 a) : L x ∈ strip δ := by
    by_cases h : (x:ℂ) ∈ U
    · have into : g (e x) ∈ e '' U := by
        by_contra out
        exact out (by rw [g.injective (off _ out)]; exact mem_image_of_mem _ h)
      obtain ⟨y,hy,ey⟩ := into
      change e.symm (g (e x)) ∈ strip δ
      rw [← ey,e.left_inv (domain (inStrip hy))]
      exact inStrip hy
    · rw [fixed _ (src x ⟨hx.1.le,hx.2⟩) h]
      exact ⟨⟨hx.1,hx.2.trans_lt ha.2⟩,by simpa using hd.1⟩
  have target (x : ℝ) (hx : x ∈ Icc 0 a) : g (e x) ∈ e.target := by
    by_cases m : g (e x) ∈ e '' U
    · obtain ⟨y,hy,ey⟩ := m
      rw [← ey]
      exact e.map_source (domain (inStrip hy))
    · rw [g.injective (off _ m)]
      exact e.map_source (src x hx)
  refine ⟨L,zero,?_,interior,?_,?_⟩
  · change e.symm (g (e a)) = _
    rw [move,e.left_inv (domain (inStrip (mem _
      ⟨by linarith [ha.2,hd.2],by linarith [hd.1]⟩)))]
  · intro x hx
    have c : ContinuousAt (g ∘ e) (x:ℂ) :=
      g.continuous.continuousAt.comp (e.continuousAt (src x hx))
    refine ⟨e.map_target (target x hx),(e.continuousAt_symm (target x hx)).comp (f := g ∘ e) c,?_⟩
    apply ((pg (e x)).comp (pos x hx)).congr
    filter_upwards [c.eventually (e.open_target.eventually_mem (target x hx))] with w hw
    exact e.right_inv hw
  · intro x hx y hy eq
    exact Complex.ofReal_injective (e.injOn (src x hx) (src y hy)
      (g.injective (e.symm.injOn (target x hx) (target y hy) eq)))

private theorem regular_prefix (e : OpenPartialHomeomorph ℂ ℂ) (h0 : ChartPositive e 0) :
    ∃ a ∈ Ioo (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) a, ChartPositive e x := by
  obtain ⟨r,rp,reg⟩ := Metric.eventually_nhds_iff.mp h0.eventually
  obtain ⟨a,ap,al⟩ := exists_between (lt_min rp zero_lt_one)
  refine ⟨a,⟨ap,(lt_min_iff.mp al).2⟩,fun x hx => reg ?_⟩
  rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2.trans_lt (lt_min_iff.mp al).1

private theorem regular_strip (e : OpenPartialHomeomorph ℂ ℂ) (h1 : ChartPositive e 1) :
    ∃ δ ∈ Ioo (0:ℝ) 1, ∀ z : ℂ, z.re ∈ Ioc (1-δ) 1 → |z.im| < δ → ChartPositive e z := by
  obtain ⟨r,rp,reg⟩ := Metric.eventually_nhds_iff.mp h1.eventually
  obtain ⟨δ,dp,dl⟩ := exists_between (lt_min (half_pos rp) zero_lt_one)
  refine ⟨δ,⟨dp,(lt_min_iff.mp dl).2⟩,fun z hz him => reg ?_⟩
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [Complex.sub_re,Complex.one_re,abs_of_nonpos (sub_nonpos.mpr hz.2),
    Complex.sub_im,Complex.one_im,sub_zero]
  linarith [hz.1,(lt_min_iff.mp dl).1]

private theorem positive_pullback (e : OpenPartialHomeomorph ℂ ℂ) {L : ℂ → ℂ} {z : ℂ}
    (m : L z ∈ e.source) (c : ContinuousAt L z) (p : ChartPositive (e ∘ L) z)
    (d : ChartPositive e (L z)) : ChartPositive L z := by
  have inv : ChartPositive e.symm (e (L z)) := d.localInverse
    ((e.open_source.eventually_mem m).mono fun _ h => e.left_inv h)
  apply (ChartPositive.comp (f := e ∘ L) (g := e.symm) inv p).congr
  filter_upwards [c.eventually (e.open_source.eventually_mem m)] with w hw
  exact (e.left_inv hw).symm

private theorem joined_parameter {L R : ℂ → ℂ} {t : ℝ}
    (eq : R =ᶠ[𝓝 (t:ℂ)] L) (left : InjOn (fun x : ℝ => L x) (Icc 0 t))
    (right : InjOn (fun x : ℝ => R x) (Icc t 1))
    (low : ∀ x ∈ Ico (0:ℝ) t, (L x).re < (L t).re)
    (high : ∀ x ∈ Ioc t 1, (L t).re < (R x).re) :
    ∃ F : ℂ → ℂ, (∀ x : ℝ, x ≤ t → F =ᶠ[𝓝 (x:ℂ)] L) ∧
      (∀ x : ℝ, t ≤ x → F =ᶠ[𝓝 (x:ℂ)] R) ∧ InjOn (fun x : ℝ => F x) (Icc 0 1) := by
  let F (z : ℂ) := if z.re ≤ t then L z else R z
  have fl (x : ℝ) (hx : x ≤ t) : F =ᶠ[𝓝 (x:ℂ)] L := by
    rcases hx.lt_or_eq with h|rfl
    · have near : ∀ᶠ w : ℂ in 𝓝 (x:ℂ), w.re < t :=
        Complex.continuous_re.continuousAt.eventually (gt_mem_nhds h)
      filter_upwards [near] with w hw
      exact ite_eq_left hw.le
    · filter_upwards [eq] with w hw
      unfold F
      split
      · rfl
      · exact hw
  have fr (x : ℝ) (hx : t ≤ x) : F =ᶠ[𝓝 (x:ℂ)] R := by
    rcases hx.lt_or_eq with h|rfl
    · have near : ∀ᶠ w : ℂ in 𝓝 (x:ℂ), t < w.re :=
        Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h)
      filter_upwards [near] with w hw
      exact ite_eq_right hw.not_ge
    · exact (fl t le_rfl).trans eq.symm
  have sep (x y : ℝ) (hx : x ∈ Icc (0:ℝ) t) (hy : y ∈ Ioc t 1) : F x ≠ F y := by
    rw [(fl x hx.2).self_of_nhds,(fr y hy.1.le).self_of_nhds]
    have le : (L x).re ≤ (L t).re := by
      rcases hx.2.lt_or_eq with h|rfl
      · exact (low x ⟨hx.1,h⟩).le
      · exact le_rfl
    exact fun h => (le.trans_lt (high y hy)).ne (congrArg Complex.re h)
  refine ⟨F,fl,fr,?_⟩
  intro x hx y hy h
  change F x = F y at h
  rcases le_or_gt x t with ax|ax <;> rcases le_or_gt y t with ay|ay
  · rw [(fl x ax).self_of_nhds,(fl y ay).self_of_nhds] at h
    exact left ⟨hx.1,ax⟩ ⟨hy.1,ay⟩ h
  · exact (sep _ _ ⟨hx.1,ax⟩ ⟨ay,hy.2⟩ h).elim
  · exact (sep _ _ ⟨hy.1,ay⟩ ⟨ax,hx.2⟩ h.symm).elim
  · rw [(fr x ax.le).self_of_nhds,(fr y ay.le).self_of_nhds] at h
    exact right ⟨ax.le,hx.2⟩ ⟨ay.le,hy.2⟩ h

/-- Join two positive C¹ endpoint germs inside the image of the open
rectangle. The resulting parametrization is injective along the segment
and has positive real Jacobian in a neighborhood of every point of it. -/
theorem smooth_connector (e : OpenPartialHomeomorph ℂ ℂ)
    (sub : {w : ℂ | w.re ∈ Icc (0:ℝ) 1 ∧ |w.im| ≤ 1} ⊆ e.source)
    (h0 : ChartPositive e 0) (h1 : ChartPositive e 1) :
    ∃ q : ℂ → ℂ, q =ᶠ[𝓝 (0:ℂ)] e ∧ q =ᶠ[𝓝 (1:ℂ)] e ∧
      (∀ t ∈ Icc (0:ℝ) 1, ChartPositive q t) ∧
      InjOn (fun t : ℝ => q t) (Icc 0 1) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, q t ∈ e '' {w : ℂ | w.re ∈ Ioo (0:ℝ) 1 ∧ |w.im| < 1} := by
  obtain ⟨a,ha,pa⟩ := regular_prefix e h0
  obtain ⟨δ,hd,reg⟩ := regular_strip e h1
  obtain ⟨L,l0,la,inside,good,inj⟩ := transport_prefix e sub ha hd pa
  let u (x : ℝ) := (L x).re
  have cu : ContinuousOn u (Icc 0 a) := by
    intro x hx
    exact (Complex.continuous_re.continuousAt.comp
      ((good x hx).2.1.comp (f := Complex.ofReal)
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have u0 : u 0 = 0 := by simp [u,l0.self_of_nhds]
  have ua : u a = 1 - δ/4 := by unfold u; rw [la,Complex.ofReal_re]
  obtain ⟨t,ht,close,low,slope⟩ := record_cut ha hd cu u0 ua
  have tr : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_lt ha.2⟩
  have m := inside t ht
  obtain ⟨ltarg,lc,lep⟩ := good t ⟨ht.1.le,ht.2⟩
  have lp := positive_pullback e ltarg lc lep (reg _ ⟨close,m.1.2.le⟩ m.2)
  obtain ⟨R,eq,r1,rp,ri,rm⟩ :=
    monotone_tail L tr lp m.1 m.2 (slope _ (horizontal_derivative lp))
  have r_end : R ((1:ℝ):ℂ) = 1 := by simpa using r1.self_of_nhds
  have tail (x : ℝ) (hx : x ∈ Ioc t 1) :
      (R x).re ∈ Ioc (L t).re 1 ∧ |(R x).im| < δ := by
    rcases hx.2.lt_or_eq with h|rfl
    · have a := rm x ⟨hx.1,h⟩
      exact ⟨⟨a.1.1,a.1.2.le⟩,a.2⟩
    · rw [r_end]
      exact ⟨⟨m.1.2,le_rfl⟩,by simpa using hd.1⟩
  obtain ⟨F,fl,fr,fi⟩ := joined_parameter eq
    (inj.mono (Icc_subset_Icc_right ht.2)) ri low (fun x hx => (tail x hx).1.1)
  have image (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : F x ∈ strip δ := by
    rcases le_or_gt x t with h|h
    · rw [(fl x h).self_of_nhds]
      exact inside _ ⟨hx.1,h.trans ht.2⟩
    · rw [(fr x h.le).self_of_nhds]
      have r := rm x ⟨h,hx.2⟩
      exact ⟨⟨m.1.1.trans r.1.1,r.1.2⟩,r.2⟩
  have zero : F =ᶠ[𝓝 (0:ℂ)] id := by
    have h := fl 0 ht.1.le
    rw [Complex.ofReal_zero] at h
    exact h.trans l0
  have one : F =ᶠ[𝓝 (1:ℂ)] id := by
    have h := fr 1 tr.2.le
    rw [Complex.ofReal_one] at h
    exact h.trans r1
  have src (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : F x ∈ e.source := by
    rcases hx.1.eq_or_lt with h|h
    · rw [← h,Complex.ofReal_zero,zero.self_of_nhds]
      exact sub (by simp)
    rcases hx.2.eq_or_lt with k|k
    · rw [k,Complex.ofReal_one,one.self_of_nhds]
      exact sub (by simp)
    have b := image _ ⟨h,k⟩
    exact sub ⟨⟨b.1.1.le,b.1.2.le⟩,b.2.le.trans hd.2.le⟩
  refine ⟨e ∘ F,zero.fun_comp e,one.fun_comp e,?_,?_,?_⟩
  · intro x hx
    rcases le_or_gt x t with h|h
    · exact (good x ⟨hx.1,h.trans ht.2⟩).2.2.congr ((fl x h).fun_comp e)
    · have r := tail x ⟨h,hx.2⟩
      have ep := reg (R x) ⟨lt_trans close r.1.1,r.1.2⟩ r.2
      exact (ep.comp (rp x ⟨h.le,hx.2⟩)).congr ((fr x h.le).fun_comp e)
  · intro x hx y hy he
    exact fi hx hy (e.injOn (src x hx) (src y hy) he)
  · intro x hx
    have b := image _ hx
    exact ⟨F x,⟨b.1,b.2.trans hd.2⟩,rfl⟩

end Teichmuller.Gardiner
end
