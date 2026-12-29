/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.CompleteRays
public import Foundations.TeichmullerSpaces.Hubbard.PeriodicPlaque

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {Y : Set X} {L : ℝ}

local notation "D" => horizontalDomain
local notation "F" => horizontalDevelopment

theorem initial_germ (A : Transversal (opposite q)) {y : ℝ} (hy : -y ∈ Ioo A.l A.r) :
    xy 0 y ∈ D A ∧ F A =ᶠ[𝓝 (xy 0 y)] (A.g ∘ fun z => I*z) := by
  have e : I*xy 0 y = ((-y:ℝ):ℂ) := by simp [rotate_xy,verticalPoint]
  have t : Tendsto (fun z => I*z) (𝓝 (xy 0 y)) (𝓝 ((-y:ℝ):ℂ)) :=
    e ▸ (continuous_const.mul continuous_id).continuousAt (x := xy 0 y)
  obtain ⟨m,g⟩ := transversal_initial _ A _ hy
  exact ⟨show I*xy 0 y ∈ sectionDomain _ A by rwa [e],g.comp_tendsto t⟩

theorem centered_rays [CompactSpace X] [ConnectedSpace X]
    (a : q.area univ = 1) (yo : IsOpen Y) (yn : Y.Nonempty) :
    ∃ (A B : Transversal (opposite q)) (y : ℝ),
      F A (xy 0 y) ∈ Y ∧
      (∀ t ≥ 0, xy t y ∈ D A) ∧ (∀ t ≥ 0, xy t (-y) ∈ D B) ∧
      F A =ᶠ[𝓝 (xy 0 y)] (F B ∘ Neg.neg) := by
  have sf := singularSet_finite (coefficient_nonzero_of_area ((opposite_area q univ).trans a))
  obtain ⟨p,py,pr⟩ : (Y \ singularSet (opposite q)).Nonempty := by
    by_contra bad
    have e := Set.not_nonempty_iff_eq_empty.mp bad
    have h := (regular_part sf yo).1
    rw [e,closure_empty] at h
    exact yn.closure.ne_empty h.symm
  obtain ⟨_,V,_,g,_,vo,_,v0,_,g0,_,_,_,_,_,ng,_⟩ := regular_local_development pr
  have ct := ng.hol.continuousOn.continuousAt (vo.mem_nhds v0)
  obtain ⟨r,rp,b⟩ := Metric.eventually_nhds_iff.mp
    ((vo.eventually_mem v0).and (show ∀ᶠ z in 𝓝 (0:ℂ), g z ∈ Y from
      ct (yo.mem_nhds (by rwa [g0]))))
  let d := r/3
  have dp : 0 < d := by unfold d; positivity
  let S := transverseRect (-d) d (-d) d
  have small (z : ℂ) (h : z ∈ S) : z ∈ Metric.ball (0:ℂ) r := by
    rw [Metric.mem_ball,dist_zero_right]
    apply lt_of_le_of_lt (norm_le_abs_re_add_abs_im _)
    have re := abs_lt.mpr (And.intro h.1 h.2.1)
    have im := abs_lt.mpr (And.intro h.2.2.1 h.2.2.2)
    dsimp [d] at re im; linarith
  let A : Transversal (opposite q) := ⟨-d,d,-d,d,by linarith,by linarith,dp,g,
    ng.mono (fun z h => (b (small z h)).1)⟩
  have neg : NaturalDevelopment (opposite q) (Neg.neg ⁻¹' V) (g ∘ Neg.neg) := by
    simpa using ng.affine_precomp vo (s := -1) (c := 0) (by norm_num)
  let B : Transversal (opposite q) := ⟨-d,d,-d,d,by linarith,by linarith,dp,g ∘ Neg.neg,
    neg.mono (fun z h => (b (y := -z) (by simpa [Metric.mem_ball] using small z h)).1)⟩
  have ha (y : ℝ) (hy : y ∈ Ioo 0 d) : -y ∈ Ioo A.l A.r :=
    ⟨neg_lt_neg hy.2,(neg_lt_zero.mpr hy.1).trans dp⟩
  have hb (y : ℝ) (hy : y ∈ Ioo 0 d) : y ∈ Ioo B.l B.r :=
    ⟨(neg_lt_zero.mpr dp).trans hy.1,hy.2⟩
  obtain ⟨y,hy,da,db⟩ := two_rays a A B dp ha hb
  have ga := (initial_germ A (ha _ hy)).2
  have gb := (initial_germ B (y := -y) (by simpa using hb _ hy)).2
  refine ⟨A,B,y,?_,da,db,?_⟩
  · rw [ga.eq_of_nhds,Function.comp_apply,rotate_xy]
    apply (b (small _ ?_)).2
    simpa [S,transverseRect,verticalPoint] using
      (show -d < -y ∧ -y < d ∧ -d < 0 ∧ 0 < d from
        ⟨(ha _ hy).1,(ha _ hy).2,neg_lt_zero.mpr dp,dp⟩)
  · have t : Tendsto (Neg.neg : ℂ → ℂ) (𝓝 (xy 0 y)) (𝓝 (xy 0 (-y))) := by
      simpa [xy] using (continuous_neg.continuousAt (x := xy 0 y)).tendsto
    filter_upwards [ga,t.eventually gb] with z hz hw
    rw [hz,Function.comp_apply (f := F B),hw]
    simp [A,B]

theorem base_rectangle (A : Transversal (opposite q)) {y t : ℝ}
    (h : verticalPoint (-y) t ∈ transverseRect A.l A.r A.b A.t) :
    xy t y ∈ D A ∧ F A (xy t y) = A.g (verticalPoint (-y) t) := by
  let R : SectionRectangle _ A := ⟨A.l,A.r,A.b,A.t,A.lr,A.bottom,A.top,A.g,A.natural,
    le_rfl,le_rfl,fun _ _ => Filter.EventuallyEq.rfl⟩
  rw [horizontal_domain_at,horizontal_at]
  exact ⟨mem_iUnion.mpr ⟨R,h⟩,sectionDevelopment_eq _ A R h⟩

/-- Shorten the transverse base, keeping the entire horizontal strip up
to the prescribed time. The shift is applied to the maximal development. -/
theorem long_germ (A : Transversal (opposite q)) {y : ℝ} (lp : 0 < L)
    (seg : ∀ t ≥ 0, xy t y ∈ D A)
    (nc : ¬ IsCompact (horizontalLeaf q (F A (xy 0 y)))) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ S : Transversal (opposite q),
      (∀ u ∈ Icc 0 (2*d), -u ∈ Ioo S.l S.r) ∧
      (∀ u ∈ Icc 0 (2*d), F S =ᶠ[𝓝 (xy 0 u)] (F A ∘ fun z => z+xy 0 (y-d))) ∧
      (∀ u ∈ Icc 0 (2*d), ∀ v ∈ Icc 0 (2*d), ∀ t ∈ Ioc 0 L,
        F S (xy t u) ≠ F S (xy 0 v) ∧ xy t u ∈ D S) := by
  have op := horizontalDomain_open A
  have nf := horizontalDevelopment_natural A
  have miss (t : ℝ) (h : t ∈ Ioc 0 L) : F A (xy t y) ≠ F A (xy 0 y) :=
    fun e => nc (compact_loop op nf h.1 (fun s hs => seg s hs.1) e.symm)
  obtain ⟨r,rp,avoid⟩ := no_short_return_near lp op nf (fun t ht => seg t ht.1) miss
  obtain ⟨R,hR⟩ := mem_iUnion.mp ((horizontal_domain_at A L y).mp (seg L lp.le))
  change verticalPoint (-y) L ∈ transverseRect R.l R.r R.b R.t at hR
  simp only [transverseRect,mem_ofPred_eq,verticalPoint,add_re,add_im,mul_re,mul_im,
    ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,sub_zero,zero_add,add_zero,ofReal_neg,neg_re,neg_im,neg_zero] at hR
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds rp),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hR.1)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hR.2.1))] with d dp dr dl du
  change 0 < d at dp
  change d < r at dr
  change d < -y - R.l at dl
  change d < R.r - -y at du
  let k := y-d
  let τ := fun z : ℂ => z-(k:ℂ)
  have n : NaturalDevelopment (opposite q) (τ ⁻¹' R.domain) (R.f ∘ τ) := by
    simpa only [one_mul,SectionRectangle.domain,τ] using R.natural.affine_precomp R.open_domain (s := 1) (c := k) (by norm_num)
  let S : Transversal (opposite q) := ⟨R.l+k,R.r+k,R.b,R.t,add_lt_add_left R.lr _,
    R.bottom,R.top,R.f ∘ τ,n.mono (by
      intro z h
      change z-(k:ℂ) ∈ transverseRect R.l R.r R.b R.t
      simp only [transverseRect,mem_ofPred_eq,sub_re,sub_im,ofReal_re,ofReal_im,sub_zero]
      exact ⟨by linarith [h.1],by linarith [h.2.1],h.2.2⟩)⟩
  have bound (u : ℝ) (hu : u ∈ Icc 0 (2*d)) : -u ∈ Ioo S.l S.r := by
    change -u ∈ Ioo (R.l+(y-d)) (R.r+(y-d))
    exact ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have dom (u : ℝ) (hu : u ∈ Icc 0 (2*d)) (t : ℝ) (ht : t ∈ Icc 0 L) :
      verticalPoint (-u) t ∈ transverseRect S.l S.r S.b S.t := by
    have h : S.b < t ∧ t < S.t := ⟨S.bottom.trans_le ht.1,ht.2.trans_lt hR.2.2.2⟩
    simpa [transverseRect,verticalPoint] using And.intro (bound u hu).1
      (And.intro (bound u hu).2 h)
  have run (u : ℝ) (hu : u ∈ Icc 0 (2*d)) (t : ℝ) (ht : t ∈ Icc 0 L) :
      F S (xy t u) = F A (xy t (u+k)) := by
    rw [(base_rectangle S (dom u hu t ht)).2,horizontal_at]
    change R.f (τ _) = _
    have eq : τ (verticalPoint (-u) t) = verticalPoint (-(u+k)) t := by simp [τ,verticalPoint]; ring
    rw [← eq]
    apply Eq.symm
    apply sectionDevelopment_eq _ A R
    have h := dom u hu t ht
    simp [τ,SectionRectangle.domain,transverseRect,verticalPoint,S] at h ⊢
    exact ⟨by linarith [h.1],by linarith [h.2.1],h.2.2⟩
  refine ⟨S,bound,?_,?_⟩
  · intro u hu
    have m := dom u hu 0 ⟨le_rfl,lp.le⟩
    have src : τ (I*xy 0 u) ∈ R.domain := by
      rw [rotate_xy]
      simp [τ,SectionRectangle.domain,transverseRect,verticalPoint,S] at m ⊢
      exact ⟨by linarith [m.1],by linarith [m.2.1],m.2.2⟩
    have ct : Continuous (fun z => τ (I*z)) := by unfold τ; fun_prop
    filter_upwards [(initial_germ S (bound u hu)).2,
      ct.continuousAt (R.open_domain.mem_nhds src)] with z hz h
    rw [hz]
    change R.f (τ (I*z)) = sectionDevelopment _ A (I*(z+xy 0 k))
    have eq : I*(z+xy 0 k) = τ (I*z) := by rw [mul_add,rotate_xy]; simp [verticalPoint,τ,sub_eq_add_neg]
    rw [eq,sectionDevelopment_eq _ A R h]
  · intro u hu v hv t ht
    have near (a : ℝ) (ha : a ∈ Icc 0 (2*d)) : a+k ∈ Metric.ball y r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; unfold k
      exact ⟨by linarith [ha.1],by linarith [ha.2]⟩
    rw [run u hu t ⟨ht.1.le,ht.2⟩,run v hv 0 ⟨le_rfl,lp.le⟩]
    exact ⟨avoid _ (near u hu) _ (near v hv) t ht,(base_rectangle S (dom u hu t ⟨ht.1.le,ht.2⟩)).1⟩

end Teichmuller.Hubbard
