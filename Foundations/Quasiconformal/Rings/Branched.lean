/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.RegularSign
public import Foundations.Quasiconformal.Rings.BranchEnergy

@[expose] public section
open Surface Surface.Weyl Thurston Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Rings.Branch
variable {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

private theorem chart_orientation {x y z : Z} (ax : x ∈ (chartAt ℂ y).source)
    (bx : x ∈ (chartAt ℂ z).source) :
    SameOrientation x (chartAt ℂ y) (chartAt ℂ z) := by
  let a := chartAt ℂ y
  let b := chartAt ℂ z
  let u := a.symm.trans b
  let v := b.symm.trans a
  have hz : a x ∈ u.source :=
    ⟨a.map_source ax, show a.symm (a x) ∈ b.source by rwa [a.left_inv ax]⟩
  have h : AnalyticAt ℂ u (a x) :=
    analyticInCharts (f := id) (p := y) (q := z) (x := x) mdifferentiable_id ax bx
  have d : DifferentiableAt ℂ v (u (a x)) := by
    rw [show u (a x) = b x from congrArg b (a.left_inv ax)]
    exact (analyticInCharts (f := id) (p := z) (q := y) (x := x)
      mdifferentiable_id bx ax).differentiableAt
  have he : v ∘ u =ᶠ[𝓝 (a x)] id := by
    filter_upwards [u.open_source.mem_nhds hz] with w hw using u.left_inv hw
  refine ((SameOrientation.of_inverse h d he).chart a ax rfl).congr .rfl ?_
  filter_upwards [a.open_source.mem_nhds ax] with w hw
  exact congrArg b (a.left_inv hw)


variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [T2Space Z] {D : Set ℂ} {p : ℂ → X} {u : X ≃ₜ Z} {K : ℝ}

private def Pos (f : ℂ → Z) (z : ℂ) : Prop :=
  (∃ V ∈ 𝓝 z, InjOn f V) ∧ SameOrientation z id (chartAt ℂ (f z) ∘ f)

omit [T2Space Z] in
private theorem compare {f : ℂ → Z} (o : IsOpen D) (c : ContinuousOn f D)
    (i : InjOn f D) (y : Z) {z : ℂ} (m : z ∈ D) (s : f z ∈ (chartAt ℂ y).source) :
    Pos f z ↔ SameOrientation z id (chartAt ℂ y ∘ f) := by
  have h : SameOrientation z (chartAt ℂ (f z) ∘ f) (chartAt ℂ y ∘ f) := by
    refine (chart_orientation (mem_chart_source ℂ (f z)) s).precomp rfl ?_ ?_
    · exact (o.eventually_mem m).mono fun _ t => c.continuousAt (o.mem_nhds t)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (o.mem_nhds m)] with w hw hd
      exact fun e => hw (i hd m e)
  exact ⟨fun t => t.2.trans h,fun t => ⟨⟨D,o.mem_nhds m,i⟩,t.trans h.symm⟩⟩

private theorem choose_sign (o : IsOpen D) (conn : IsPreconnected D)
    (dp : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D) (q : Surface.FiniteType.RingQC K u) :
    ∃ b : Bool, ∀ x ∈ D, ∀ᶠ y in 𝓝[≠] x, Pos (u ∘ p) y ↔ b = false := by
  let f := u ∘ p
  have c : ContinuousOn f D := u.continuous.comp_continuousOn dp.continuousOn
  apply common_sign o conn
  intro x hx
  filter_upwards [sheets o dp x hx] with y h
  obtain ⟨V,v,m,i,j|a⟩ := h
  · let w := f y
    let W := V ∩ f ⁻¹' (chartAt ℂ w).source
    have ow : IsOpen W := (c.mono i).isOpen_inter_preimage v (chartAt ℂ w).open_source
    have yw : y ∈ W := ⟨m,mem_chart_source _ _⟩
    have l : W ⊆ D := inter_subset_left.trans i
    obtain ⟨r,t,k⟩ := q.patch (dp.mono l) (j.mono inter_subset_left) w (fun _ h => h.2)
    have e := orientation_local ow t k (fun os sub => r.open_image ow os sub) yw
    have a' {z : ℂ} := compare (z := z) ow (c.mono l) (u.injective.comp_injOn (j.mono inter_subset_left)) w
    filter_upwards [e,ow.eventually_mem yw] with z hz mz
    exact (a' yw yw.2).trans (hz.trans (a' mz mz.2).symm)
  · have n : ∀ z ∈ V, ¬Pos f z := by
      rintro z hz ⟨⟨W,nw,iw⟩,_⟩
      have ev : ∀ᶠ t in 𝓝[≠] z, t ≠ z ∧ t ∈ W ∩ V := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (inter_mem nw (v.mem_nhds hz))] with t a b using ⟨a,b⟩
      obtain ⟨t,ne,tw,tv⟩ := ev.exists
      exact ne (iw tw (mem_of_mem_nhds nw) (congrArg u ((a t tv).trans (a z hz).symm)))
    exact (v.eventually_mem m).mono fun z hz => iff_of_false (n _ m) (n _ hz)


open Quasiconformal.Tensor Surface.Beltrami

private theorem oriented_bound {f : ℂ → ℂ} (r : RingOn K D f)
    (o : IsOpen D) (c : ContinuousOn f D) (i : InjOn f D)
    (j : ∀ᵐ z, z ∈ D → 0 ≤ jac (fderiv ℝ f z)) :
    Admissible D f ∧ ∀ᵐ z, z ∈ D → bound ((K-1)/(K+1)) f z := by
  have a := r.admissible o c i
  refine ⟨a,?_⟩
  filter_upwards [j,a.2.1] with z l t m
  exact ⟨t m,r.sharp_ratio o c i z m (t m) (l m)⟩

theorem branched (q : Surface.FiniteType.RingQC K u) : Surface.FiniteType.AnalyticQC K u := by
  refine ⟨q.1,?_⟩
  intro D o conn p dp
  let f := u ∘ p
  have c : ContinuousOn f D := u.continuous.comp_continuousOn dp.continuousOn
  obtain ⟨b,h⟩ := choose_sign o conn dp q
  refine ⟨b,fun y => ?_⟩
  let T := D ∩ f ⁻¹' (chartAt ℂ y).source
  let F := chartAt ℂ y ∘ f
  have ot : IsOpen T := c.isOpen_inter_preimage o (chartAt ℂ y).open_source
  have ct : ContinuousOn F T := (chartAt ℂ y).continuousOn.comp (c.mono inter_subset_left)
    (fun _ m => m.2)
  have cc : ContinuousOn (chartValue f b y) T := by
    cases b
    · exact ct
    · exact ct.star
  have kp : 0 < K+1 := by linarith [q.1]
  apply extend_patch ot cc (div_nonneg (sub_nonneg.mpr q.1) kp.le)
    ((div_lt_one kp).mpr (by linarith))
  intro x hx
  obtain ⟨U,iU,ou,xu⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h x hx.1))
  filter_upwards [sheets o dp x hx.1,mem_nhdsWithin_of_mem_nhds (ot.mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds (ou.mem_nhds xu),self_mem_nhdsWithin] with z sh zt zu ne
  obtain ⟨V,v,m,_,a⟩ := sh
  let W := (V ∩ T ∩ U) \ {x}
  have ow : IsOpen W := ((v.inter ot).inter ou).sdiff isClosed_singleton
  have zw : z ∈ W := ⟨⟨⟨m,zt⟩,zu⟩,ne⟩
  have wt : W ⊆ T := fun _ t => t.1.1.2
  have wd : W ⊆ D := wt.trans inter_subset_left
  have wv : W ⊆ V := fun _ t => t.1.1.1
  refine ⟨W,ow,zw,?_⟩
  rcases a with j|a
  · obtain ⟨r,cf,jf⟩ := q.patch (dp.mono wd) (j.mono wv) y (fun _ l => (wt l).2)
    have s (w : ℂ) (l : w ∈ W) : SameOrientation w id F ↔ b = false :=
      (compare ow (c.mono wd) (u.injective.comp_injOn (j.mono wv)) y l (wt l).2).symm.trans
        (iU l.1.2 l.2)
    have cont (w : ℂ) (l : w ∈ W) : ∀ᶠ t in 𝓝 w, ContinuousAt F t :=
      (ow.eventually_mem l).mono fun _ t => cf.continuousAt (ow.mem_nhds t)
    cases b
    · apply oriented_bound r ow cf jf
      exact Eventually.of_forall fun w l => (orientation_jac (cont w l)).2 ((s w l).mpr rfl)
    · apply oriented_bound r.conj ow cf.star (fun _ t _ k e => jf t k (by simpa using congrArg star e))
      filter_upwards [(r.admissible ow cf jf).2.1] with w d l
      have neg : jac (fderiv ℝ F w) ≤ 0 :=
        le_of_not_gt fun g => Bool.noConfusion ((s w l).mp ((orientation_jac (cont w l)).1 g))
      change 0 ≤ jac (fderiv ℝ (Complex.conjCLE ∘ F) w)
      rw [(Complex.conjCLE.hasFDerivAt.comp w (show DifferentiableAt ℝ F w from d l).hasFDerivAt).fderiv]
      simp [jac,Complex.mul_im] at neg ⊢
      linarith
  · let A := chartValue f b y
    have e : EqOn A (fun _ => A z) W := by
      intro w l
      have eq : f w = f z := congrArg u (a w (wv l))
      cases b <;> simp [A,chartValue,eq]
    refine ⟨(Admissible.smooth ow (φ := fun _ => A z) contDiff_const).congr ow e,?_⟩
    refine Eventually.of_forall fun w l => ?_
    have dg : HasFDerivAt A (0 : ℂ →L[ℝ] ℂ) w :=
      (hasFDerivAt_const (A z) w).congr_of_eventuallyEq ((ow.eventually_mem l).mono fun _ t => e t)
    change bound _ A w
    refine ⟨dg.differentiableAt,?_⟩
    rw [dg.fderiv]
    simp [dbar,dz]

end Quasiconformal.Rings.Branch
end
