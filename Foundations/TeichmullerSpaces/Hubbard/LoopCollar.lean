/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.PieceCover

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]
  {p : X}

omit [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X] in
theorem loop_collar (loop : HasLoop q p) :
    ∃ (J : Set X) (R : ReturnBox q J), R.cylinder = true ∧
      InjOn R.f (flowBox R.T R.H) ∧ InjOn (fun y => R.f (xy 0 y)) R.base ∧
      ∃ y ∈ R.base, R.f (xy 0 y) = p := by
  obtain ⟨A,b,bp,dom,start,hit⟩ := loop
  let f := horizontalDevelopment A
  let D := horizontalDomain A
  have op := horizontalDomain_open A
  have nf := horizontalDevelopment_natural A
  obtain ⟨U,uo,u0,ud,iu⟩ := nf.locally_injective q op (dom 0 ⟨le_rfl,bp.le⟩)
  have tr : ∀ᶠ z in 𝓝 (xy 0 0), f z ∈ ({p} : Set X) → z.re = 0 := by
    filter_upwards [uo.mem_nhds u0] with z hz e
    rw [iu hz u0 ((mem_singleton_iff.mp e).trans start.symm)]
    simp [xy]
  obtain ⟨T,tp,seg,_,back,miss⟩ := first_return_of_hit nf isClosed_singleton bp dom
    (mem_singleton_iff.mpr start) tr (mem_singleton_iff.mpr hit)
  obtain ⟨V,vo,vt,vd,iv⟩ := nf.locally_injective q op (seg T ⟨tp.le,le_rfl⟩)
  let g := fun w : ℝ × ℝ => xy w.1 w.2
  have cg : Continuous g := by unfold g xy; fun_prop
  obtain ⟨d,dp,near⟩ := Metric.isOpen_iff.mp (vo.preimage cg) (T,0) vt
  obtain ⟨s,hs⟩ := exists_between (max_lt tp (sub_lt_self T dp))
  obtain ⟨sp,sd⟩ := max_lt_iff.mp hs.1
  obtain ⟨r,rp,short⟩ := no_short_return_near sp op nf
    (fun t ht => seg t ⟨ht.1,ht.2.trans hs.2.le⟩)
    (fun t ht e => miss t ⟨ht.1,ht.2.trans_lt hs.2⟩ (mem_singleton_iff.mpr (e.trans start)))
  obtain ⟨W,Y,_,yo,ww,yy,sub⟩ := generalized_tube_lemma
    isCompact_Icc isCompact_singleton (op.preimage cg)
    (show Icc 0 T ×ˢ ({0} : Set ℝ) ⊆ g ⁻¹' D from by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      change y = 0 at hy
      subst y; exact seg t ht)
  have sh := horizontal_translation nf op tp seg (start.trans (mem_singleton_iff.mp back).symm)
  have c : Continuous (xy 0) := by unfold xy; fun_prop
  have prop : ∀ᶠ y in 𝓝 (0:ℝ), y ∈ Y ∧ y ∈ Metric.ball 0 r ∧ y ∈ Metric.ball 0 d ∧
      xy 0 y ∈ U ∧ f (xy 0 y) = f (xy T y) := by
    filter_upwards [yo.mem_nhds (yy (mem_singleton _)),Metric.ball_mem_nhds _ rp,
      Metric.ball_mem_nhds _ dp,c.continuousAt (x := 0) (uo.mem_nhds u0),
      c.continuousAt.eventually sh] with y hy hr hd hu e
    exact ⟨hy,hr,hd,hu,by simpa [xy,f] using e⟩
  obtain ⟨a,ap,small⟩ := Metric.eventually_nhds_iff.mp prop
  let k := a/2
  have kp : 0 < k := half_pos ap
  have good (y : ℝ) (hy : y ∈ Icc (-k) k) := small (y := y) (by
    rw [Real.dist_eq,sub_zero,abs_lt]
    unfold k at hy; constructor <;> linarith [hy.1,hy.2])
  let J := (fun y => f (xy 0 y)) '' Ioo (-k) k
  have endpt (t y : ℝ) (ht : t ∈ Icc s T) (hy : y ∈ Icc (-k) k) : xy t y ∈ V := by
    apply near (a := (t,y))
    rw [Metric.mem_ball,Prod.dist_eq]
    refine max_lt ?_ (good _ hy).2.2.1
    simp only [Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have ret (y : ℝ) (hy : y ∈ Ioo (-k) k) : FirstReturn D f J y T := by
    have m := Ioo_subset_Icc_self hy
    have h := good y m
    refine ⟨tp,fun t ht => sub (a := (t,y)) ⟨ww ht,h.1⟩,⟨y,hy,rfl⟩,⟨y,hy,h.2.2.2.2⟩,?_⟩
    rintro t ht ⟨v,hv,e⟩
    have n := Ioo_subset_Icc_self hv
    rcases le_total t s with l|l
    · exact short y h.2.1 v (good v n).2.1 t ⟨ht.1,l⟩ e.symm
    have eq := iv (endpt t y ⟨l,ht.2.le⟩ m) (endpt T v ⟨hs.2.le,le_rfl⟩ n)
      (e.symm.trans (good v n).2.2.2.2)
    exact ht.2.ne (by simpa [xy] using congrArg Complex.re eq)
  have kk : -k < k := by linarith
  let B := returnBox_of_interval kk tp op nf ret
  have shift (t y : ℝ) : xy t y+((-k:ℝ):ℂ)*I = xy t (y-k) := by simp [xy]; ring
  have inc (y : ℝ) (hy : y ∈ B.base) : y-k ∈ Icc (-k) k := by
    change y ∈ Ioo 0 (k - -k) at hy
    constructor <;> linarith [hy.1,hy.2]
  have seam (y : ℝ) (hy : y ∈ B.base) : B.f (xy 0 y) = B.f (xy B.T y) := by
    change f (xy 0 y+((-k:ℝ):ℂ)*I) = f (xy T y+((-k:ℝ):ℂ)*I)
    rw [shift,shift]; exact (good _ (inc y hy)).2.2.2.2
  have gb : GoodBox B 0 := by
    refine ⟨tp,?_,?_⟩
    · intro y hy
      change y ∈ Icc 0 (k - -k) at hy
      change xy 0 y+((-k:ℝ):ℂ)*I ∈ D
      rw [shift]; exact ud (good _ (show y-k ∈ Icc (-k) k by constructor <;> linarith [hy.1,hy.2])).2.2.2.1
    intro y hy v hv e
    change f (xy 0 y+((-k:ℝ):ℂ)*I) = f (xy 0 v+((-k:ℝ):ℂ)*I) at e
    rw [shift,shift] at e
    have h := iu (good _ (inc y hy)).2.2.2.1 (good _ (inc v hv)).2.2.2.1 e
    simpa [xy] using congrArg Complex.im h
  refine ⟨J,{B with cylinder := true, seam := fun _ => seam},rfl,B.embedded gb,gb.2.2,k,?_,?_⟩
  · change k ∈ Ioo 0 (k - -k); exact ⟨kp,by linarith⟩
  change f (xy 0 k+((-k:ℝ):ℂ)*I) = p
  rw [shift,sub_self]; exact start
end Teichmuller.Hubbard
