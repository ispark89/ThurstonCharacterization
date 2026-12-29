/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.LocallyUniformLimit
@[expose] public section

open Filter Topology Set Metric Complex InnerProductSpace

namespace Uniformization.Perron
variable {c z : ℂ} {R M : ℝ}

lemma variation {F : ℂ → ℂ} (d : AnalyticOnNhd ℂ F (ball c R))
    (rp : 0 < R) (mp : 0 < M) (bd : ∀ w ∈ ball c R, (F w).re - (F c).re ≤ M)
    (hz : z ∈ ball c (R/2)) : ‖F z - F c‖ ≤ 2*M := by
  have a : ∀ w ∈ ball (0 : ℂ) R, w+c ∈ ball c R := by
    intro w hw
    simpa [mem_ball, dist_eq_norm] using hw
  have b : ‖z-c‖ < R/2 := by simpa [mem_ball, dist_eq_norm] using hz
  have q := borelCaratheodory_zero (f := fun w => F (w+c) - F c) (z := z-c) mp
    (fun w hw => (((d _ (a w hw)).differentiableAt.comp w
      (differentiableAt_id.add_const c)).sub_const _).differentiableWithinAt)
    (fun w hw => show (F (w+c) - F c).re ≤ M from bd _ (a w hw)) rp
    (by rw [mem_ball, dist_zero_right]; linarith) (by simp)
  rw [sub_add_cancel] at q
  exact q.trans ((div_le_iff₀ (by linarith : 0 < R - ‖z-c‖)).mpr
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

lemma harnack {u v : ℂ → ℝ} (hu : HarmonicOnNhd u (ball c R))
    (hv : HarmonicOnNhd v (ball c R)) (rp : 0 < R) (mp : 0 < M)
    (le : ∀ w ∈ ball c R, u w ≤ v w) (gap : v c - u c ≤ M)
    (hz : z ∈ ball c (R/2)) : v z - u z ≤ 3*M := by
  obtain ⟨F,d,e⟩ := (hu.sub hv).exists_analyticOnNhd_ball_re_eq
  have E (w) (hw : w ∈ ball c R) : (F w).re = u w - v w := e hw
  have ec := E c (mem_ball_self rp)
  have q := variation d rp mp (by
    intro w hw
    rw [E w hw, ec]
    linarith [le w hw]) hz
  have t := (abs_le.mp ((abs_re_le_norm _).trans q)).1
  rw [sub_re, ec, E z (ball_subset_ball (by linarith : R/2 ≤ R) hz)] at t
  linarith

/-- A uniform approximation criterion, using normalized holomorphic lifts. -/
theorem harmonic_of_approx {U : ℂ → ℝ} (rp : 0 < R)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ h : ℂ → ℝ, HarmonicOnNhd h (ball c R) ∧
      ∀ w ∈ ball c R, h w ≤ U w ∧ U w ≤ h w + ε) : HarmonicAt U c := by
  let t (n : ℕ) := 1 / ((n : ℝ)+1)
  have tp (n) : 0 < t n := by unfold t; positivity
  have tl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose h dh bh using fun n => approx _ (tp n)
  choose F d e using fun n => (dh n).exists_analyticOnNhd_ball_re_eq
  let G (n : ℕ) (w : ℂ) := F n w - F n c + U c
  have dg (n) : AnalyticOnNhd ℂ (G n) (ball c R) :=
    fun w hw => ((d n w hw).sub analyticAt_const).add analyticAt_const
  have bg (n) (w) (hw : w ∈ ball c R) :
      U w - t n ≤ (G n w).re ∧ (G n w).re ≤ U w + t n := by
    simp only [G, add_re, sub_re, ofReal_re]
    have hc := mem_ball_self (x := c) rp
    rw [show (F n w).re = h n w from e n hw, show (F n c).re = h n c from e n hc]
    constructor <;> linarith [bh n w hw, bh n c hc]
  have sub : ball c (R/2) ⊆ ball c R := ball_subset_ball (by linarith)
  have cu : UniformCauchySeqOn G atTop (ball c (R/2)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hp
    obtain ⟨N,b⟩ := eventually_atTop.1 (tl.eventually (gt_mem_nhds (by linarith : 0 < ε/4)))
    refine ⟨N, fun m hm n hn w hw => ?_⟩
    have q := variation (F := fun x => G m x - G n x)
      (fun x hx => (dg m x hx).sub (dg n x hx)) rp (add_pos (tp m) (tp n)) (by
        intro x hx
        rw [show G m c - G n c = 0 by simp [G], zero_re, sub_re]
        linarith [bg m x hx, bg n x hx]) hw
    rw [show G m c - G n c = 0 by simp [G], sub_zero] at q
    rw [dist_eq_norm]
    exact q.trans_lt (by linarith [b m hm, b n hn])
  let g (w : ℂ) := limUnder atTop (fun n => G n w)
  have lim (w) (hw : w ∈ ball c (R/2)) : Tendsto (fun n => G n w) atTop (𝓝 (g w)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cu.cauchySeq hw))
  have D := (cu.tendstoUniformlyOn_of_tendsto lim).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun n => (dg n).differentiableOn.mono sub) isOpen_ball
  have hc : ball c (R/2) ∈ 𝓝 c := ball_mem_nhds _ (by positivity)
  apply (harmonicAt_congr_nhds (f₁ := fun w => (g w).re) (f₂ := U) ?_).mp
    ((D.analyticAt hc).harmonicAt_re)
  filter_upwards [hc] with w hw
  apply tendsto_nhds_unique (continuous_re.continuousAt.tendsto.comp (lim w hw))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tl.const_sub (U w)) (by simpa using tl.const_add (U w))
    (fun n => (bg n w (sub hw)).1) (fun n => (bg n w (sub hw)).2)

open scoped ComplexConjugate

def Submean (u : ℂ → ℝ) (D : Set ℂ) : Prop :=
  ∀ x r, 0 < r → closedBall x r ⊆ D → u x ≤ Real.circleAverage u x r

lemma comparison {u h : ℂ → ℝ} (rp : 0 < R)
    (cu : ContinuousOn u (closedBall c R)) (su : Submean u (ball c R))
    (dh : HarmonicContOnCl h (ball c R)) (bd : ∀ w ∈ sphere c R, u w ≤ h w)
    (hz : z ∈ ball c R) : u z ≤ h z := by
  by_contra! bad
  let a := (u z - h z) / (2 * R^2)
  have ap : 0 < a := div_pos (sub_pos.mpr bad) (by positivity)
  have az : a * R^2 < u z - h z := by
    unfold a
    field_simp
    linarith
  let V (w : ℂ) := u w - h w + a * ‖w-c‖^2
  have ch := dh.continuousOn
  rw [closure_ball c rp.ne'] at ch
  have cv : ContinuousOn V (closedBall c R) := (cu.sub ch).add (by fun_prop)
  obtain ⟨x,hx,mx⟩ := (isCompact_closedBall c R).exists_isMaxOn
    ⟨z,ball_subset_closedBall hz⟩ cv
  have ix : x ∈ ball c R := by
    apply lt_of_le_of_ne (mem_closedBall.mp hx)
    intro he
    have b : V z ≤ V x := mx (ball_subset_closedBall hz)
    unfold V at b
    rw [← dist_eq_norm, ← dist_eq_norm, he] at b
    linarith [bd x (mem_sphere.mpr he), mul_nonneg ap.le (sq_nonneg (dist z c))]
  obtain ⟨r,pr,s⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds ix)
  let L (w : ℂ) := ((2*a : ℝ) : ℂ) * conj (x-c) * (w-x)
  let H := h - (fun w => (L w).re) + (fun _ => u x - h x - a*r^2)
  have dL : HarmonicOnNhd (fun w => (L w).re) (closedBall x r) := by
    intro w _
    exact (show AnalyticAt ℂ L w by unfold L; fun_prop).harmonicAt_re
  have dH : HarmonicOnNhd H (closedBall x r) :=
    ((dh.harmonicOnNhd.mono s).sub dL).add (fun _ _ => harmonicAt_const _)
  have I := sphere_subset_closedBall.trans s
  have b : u x ≤ H x := by
    apply (su x r pr s).trans
    have eq : Real.circleAverage H x r = H x :=
      InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos pr])
    rw [← eq]
    apply Real.circleAverage_mono
      ((cu.mono (I.trans ball_subset_closedBall)).circleIntegrable pr.le)
      ((dH.continuousOn.mono sphere_subset_closedBall).circleIntegrable pr.le)
    rw [abs_of_pos pr]
    intro w hw
    have b : V w ≤ V x := mx (ball_subset_closedBall (I hw))
    have e : ‖w-x‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hw
    have iden : a * ‖w-c‖^2 = a * ‖x-c‖^2 + (L w).re + a*r^2 := by
      rw [← e]
      simp only [L, Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im,
        ofReal_re, ofReal_im, conj_re, conj_im]
      ring
    simp only [H, Pi.add_apply, Pi.sub_apply]
    unfold V at b
    linarith
  simp [H,L] at b
  linarith [mul_pos ap (sq_pos_of_pos pr)]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

def Harmonic (f : X → ℝ) : Prop :=
  ∀ e ∈ atlas ℂ X, HarmonicOnNhd (f ∘ e.symm) e.target

structure Subharmonic (f : X → ℝ) : Prop where
  cont : Continuous f
  mean : ∀ e ∈ atlas ℂ X, Submean (f ∘ e.symm) e.target

lemma Harmonic.subharmonic {f : X → ℝ} (hf : Harmonic f) : Subharmonic f := by
  constructor
  · rw [continuous_iff_continuousAt]
    intro x
    let e := chartAt ℂ x
    have hx : x ∈ e.source := mem_chart_source ℂ x
    have h := (hf e (chart_mem_atlas ℂ x)).continuousOn.continuousAt
      (e.open_target.mem_nhds (e.map_source hx))
    apply (h.comp (e.continuousAt hx)).congr
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp [Function.comp_def, e.left_inv hy]
  · intro e he x r pr s
    exact le_of_eq (InnerProductSpace.HarmonicOnNhd.circleAverage_eq
      ((hf e he).mono (by rwa [abs_of_pos pr]))).symm

lemma Subharmonic.max {f g : X → ℝ} (hf : Subharmonic f) (hg : Subharmonic g) :
    Subharmonic (fun x => max (f x) (g x)) := by
  refine ⟨hf.cont.max hg.cont, ?_⟩
  intro e he x r pr s
  have ci (v : X → ℝ) (hv : Continuous v) : CircleIntegrable (v ∘ e.symm) x r :=
    ((hv.comp_continuousOn e.continuousOn_symm).mono
      (sphere_subset_closedBall.trans s)).circleIntegrable pr.le
  have cm := ci _ (hf.cont.max hg.cont)
  exact max_le ((hf.mean e he x r pr s).trans (Real.circleAverage_mono
    (ci f hf.cont) cm (fun _ _ => le_max_left _ _)))
    ((hg.mean e he x r pr s).trans (Real.circleAverage_mono
      (ci g hg.cont) cm (fun _ _ => le_max_right _ _)))

structure Family (S : Set (X → ℝ)) : Prop where
  nonempty : S.Nonempty
  bound : ∃ M : ℝ, ∀ f ∈ S, ∀ x, |f x| ≤ M
  sub : ∀ f ∈ S, Subharmonic f
  max : ∀ f ∈ S, ∀ g ∈ S, (fun x => Max.max (f x) (g x)) ∈ S
  replace : ∀ e ∈ atlas ℂ X, ∀ c R, 0 < R → closedBall c R ⊆ e.target →
    ∀ f ∈ S, ∃ g ∈ S, HarmonicOnNhd (g ∘ e.symm) (ball c R) ∧
      EqOn g f (e.symm '' ball c R)ᶜ

noncomputable def envelope (S : Set (X → ℝ)) (x : X) :=
  sSup ((fun f => f x) '' S)

variable {S : Set (X → ℝ)}

lemma Family.raise (A : Family S) (e : OpenPartialHomeomorph X ℂ) (he : e ∈ atlas ℂ X)
    (rp : 0 < R) (s : closedBall c R ⊆ e.target) (f) (hf : f ∈ S) :
    ∃ g ∈ S, HarmonicOnNhd (g ∘ e.symm) (ball c R) ∧
      ∀ w ∈ ball c R, f (e.symm w) ≤ g (e.symm w) := by
  obtain ⟨g,hg,d,eq⟩ := A.replace e he c R rp s f hf
  have co (v) (hv : v ∈ S) := ((A.sub v hv).cont.comp_continuousOn e.continuousOn_symm).mono s
  refine ⟨g,hg,d,fun w hw => comparison rp (co f hf)
    (fun x r p t => (A.sub f hf).mean e he x r p (t.trans (ball_subset_closedBall.trans s)))
    (h := g ∘ e.symm) ⟨d, by rw [closure_ball c rp.ne']; exact co g hg⟩ ?_ hw⟩
  intro y hy
  apply le_of_eq
  symm
  apply eq
  rintro ⟨v,hv,h⟩
  have a := e.symm.injOn (s (ball_subset_closedBall hv)) (s (sphere_subset_closedBall hy)) h
  subst v
  exact (mem_ball.mp hv).ne (mem_sphere.mp hy)

lemma Family.le (A : Family S) {f} (hf : f ∈ S) (x : X) : f x ≤ envelope S x := by
  obtain ⟨M,b⟩ := A.bound
  refine le_csSup ⟨M, ?_⟩ (mem_image_of_mem (fun g => g x) hf)
  rintro _ ⟨g,hg,rfl⟩
  exact (le_abs_self _).trans (b g hg x)

lemma Family.near (A : Family S) (x : X) {t : ℝ} (tp : 0 < t) :
    ∃ f ∈ S, envelope S x - t < f x := by
  obtain ⟨_,⟨f,hf,rfl⟩,b⟩ := exists_lt_of_lt_csSup
    (A.nonempty.image (fun g => g x)) (sub_lt_self (envelope S x) tp)
  exact ⟨f,hf,b⟩

/-- Hubbard I, Proposition 1.2.3. The estimates only use a single chart at a time. -/
theorem Family.harmonic_envelope (A : Family S) : Harmonic (envelope S) := by
  intro e he x hx
  obtain ⟨r,rp,s⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds hx)
  apply harmonic_of_approx (R := r/2) (by positivity)
  intro ε ep
  have tp : 0 < ε/4 := by positivity
  obtain ⟨f,hf,bf⟩ := A.near (e.symm x) tp
  obtain ⟨g,hg,dg,fg⟩ := A.raise e he rp s f hf
  refine ⟨g ∘ e.symm,dg.mono (ball_subset_ball (by linarith)),fun w hw => ⟨A.le hg _,?_⟩⟩
  obtain ⟨v,hv,bv⟩ := A.near (e.symm w) tp
  obtain ⟨k,hk,dk,bk⟩ := A.raise e he rp s _ (A.max g hg v hv)
  have q := harnack dg dk rp tp (fun y hy => (le_max_left _ _).trans (bk y hy))
    (by simp only [Function.comp_apply]; linarith [fg x (mem_ball_self rp), A.le hk (e.symm x)]) hw
  have b : v (e.symm w) ≤ k (e.symm w) :=
    (le_max_right _ _).trans (bk w (ball_subset_ball (by linarith : r/2 ≤ r) hw))
  simp only [Function.comp_apply] at q ⊢
  linarith

theorem Family.continuous_envelope (A : Family S) : Continuous (envelope S) :=
  A.harmonic_envelope.subharmonic.cont

theorem constant_family (a : ℝ) : Family ({fun _ : X => a} : Set (X → ℝ)) := by
  have h : Harmonic (fun _ : X => a) := fun _ _ _ _ => harmonicAt_const a
  refine ⟨singleton_nonempty _, ⟨|a|, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ rfl _
    exact le_rfl
  · rintro _ rfl
    exact h.subharmonic
  · rintro _ rfl _ rfl
    simp
  · rintro e he c R rp s _ rfl
    exact ⟨_,rfl,(h e he).mono (ball_subset_closedBall.trans s),fun _ _ => rfl⟩

end Uniformization.Perron
