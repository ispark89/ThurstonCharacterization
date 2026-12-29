/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.RelativeSmoothing
public import Foundations.TeichmullerSpaces.Gardiner.PlanarGerm

@[expose] public section

/-! # Smoothing near finitely many points in a relative marking class

A change between two oriented topological charts can be straightened to
a translation on a smaller disk. The correction is supported in any
prescribed neighborhood. Compact-open stability then keeps the relative
class unchanged while the corrections are iterated at finitely many points.
-/

open Set Filter Topology Surface Surface.Isotopy Thurston
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner

section Germs
variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- The centered chart test for `PositiveC1` at a single point. -/
def PositiveC1At (u : X ≃ₜ Z) (x : X) : Prop :=
  ChartPositive (chartAt ℂ (u x) ∘ u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

theorem PositiveC1At.congr {u v : X ≃ₜ Z} {x : X}
    (h : PositiveC1At u x) (eq : v =ᶠ[𝓝 x] u) : PositiveC1At v x := by
  unfold PositiveC1At at *
  rw [eq.self_of_nhds]
  apply h.congr
  let a := chartAt ℂ x
  have hx : x ∈ a.source := mem_chart_source _ _
  have t : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
    simpa only [a.left_inv hx] using (a.continuousAt_symm (a.map_source hx)).tendsto
  filter_upwards [t.eventually eq] with w hw
  exact congrArg (chartAt ℂ (u x)) hw

theorem ChartPositive.eventually {f : ℂ → ℂ} {z : ℂ} (h : ChartPositive f z) :
    ∀ᶠ w in 𝓝 z, ChartPositive f w := by
  obtain ⟨d,p⟩ := chartPositive_iff.mp h
  have c : ContinuousAt (fun w => (fderiv ℝ f w).det) z :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (d.continuousAt_fderiv one_ne_zero)
  filter_upwards [d.eventually (by norm_num),c.eventually (lt_mem_nhds p)] with w dw pw
  exact chartPositive_iff.mpr ⟨dw,pw⟩

theorem isOpen_positiveC1At [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Z]
    (u : X ≃ₜ Z) : IsOpen {x | PositiveC1At u x} := by
  refine isOpen_iff_mem_nhds.mpr fun x h => ?_
  let a := chartAt ℂ x
  let b := chartAt ℂ (u x)
  have hx : x ∈ a.source := mem_chart_source _ _
  have hy : u x ∈ b.source := mem_chart_source _ _
  have pos : ChartPositive (b ∘ u ∘ a.symm) (a x) := h
  filter_upwards [a.open_source.eventually_mem hx,
    u.continuous.continuousAt.eventually (b.open_source.eventually_mem hy),
    (a.continuousAt hx).eventually pos.eventually] with y ay by' pos'
  exact ChartPositive.rechart (u := u) (i := x) (j := u x) (i' := y) (j' := u y)
    pos' ay by' (mem_chart_source _ _) (mem_chart_source _ _)

end Germs

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]

/-- Match two oriented charts up to a translation near a common point.
The source correction agrees with the identity near every point outside U. -/
theorem match_oriented_charts {a b : OpenPartialHomeomorph S ℂ}
    (ha : OrientedChart a) (hb : OrientedChart b) {x : S}
    (ax : x ∈ a.source) (bx : x ∈ b.source)
    {U : Set S} (op : IsOpen U) (xu : x ∈ U) :
    ∃ r : S ≃ₜ S, r x = x ∧ (∀ y ∉ U, r =ᶠ[𝓝 y] id) ∧
      (b ∘ r ∘ a.symm) =ᶠ[𝓝 (a x)] (fun w => w + (b x - a x)) := by
  let t := b x - a x
  let c := b.trans (Homeomorph.addRight (-t)).toOpenPartialHomeomorph
  have hc : OrientedChart c := oriented_translate b hb t
  have cx : x ∈ c.source := ⟨bx,trivial⟩
  have center : c x = a x := by
    change b x + -(b x - a x) = a x
    abel
  let e := c.symm.trans a
  have he : a x ∈ e.source := by
    rw [← center]
    exact ⟨c.map_source cx,show c.symm (c x) ∈ a.source by rwa [c.left_inv cx]⟩
  have fix : e (a x) = a x := by
    change a (c.symm (a x)) = _
    rw [← center,c.left_inv cx,center]
  have same : SameOrientation (a x) id e := by
    rw [← center]
    exact oriented_change hc ha cx ax
  let V := a.target ∩ a.symm ⁻¹' U
  have vo : IsOpen V := a.symm.continuousOn.isOpen_inter_preimage a.open_target op
  have av : a x ∈ V := ⟨a.map_source ax,show a.symm (a x) ∈ U by rwa [a.left_inv ax]⟩
  obtain ⟨g,K,cp,sub,off,eg⟩ := extend_positive_germ e he fix same vo av
  have ka : K ⊆ a.target := sub.trans inter_subset_left
  obtain ⟨r,on,away⟩ := transplant a g cp ka off
  refine ⟨r,?_,?_,?_⟩
  · rw [on x ax,eg.self_of_nhds,fix,a.left_inv ax]
  · intro y hy
    have miss : y ∉ a.symm '' K := by
      rintro ⟨w,hw,rfl⟩
      exact hy (sub hw).2
    have closed := (cp.image_of_continuousOn (a.symm.continuousOn.mono ka)).isClosed
    filter_upwards [closed.isOpen_compl.eventually_mem miss] with z hz
    exact away z hz
  · filter_upwards [eg,e.open_source.eventually_mem he,a.open_target.eventually_mem av.1]
      with w eq hw aw
    have hs : c.symm w ∈ a.source := hw.2
    have hc' : b (c.symm w) + -t = w := c.right_inv hw.1
    change b (r (a.symm w)) = w + t
    rw [on _ (a.map_target aw),a.right_inv aw,eq]
    change b (a.symm (a (c.symm w))) = _
    rw [a.left_inv hs]
    exact sub_eq_iff_eq_add.mp hc'

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S]
  {P : Set S} {M N : MarkedRiemannSurface S P}

/-- Straighten the change of markings at one point. Its value there and all
germs outside U are unchanged. -/
theorem smooth_marking_at (u : M.X ≃ₜ N.X) (pos : IsOrientationPreservingMarking (M.f.trans u))
    {x : S} {U : Set S} (op : IsOpen U) (xu : x ∈ U) :
    ∃ v : M.X ≃ₜ N.X, v (M.f x) = u (M.f x) ∧
      (∀ y ∉ U, v =ᶠ[𝓝 (M.f y)] u) ∧ PositiveC1At v (M.f x) := by
  let a := chartAt ℂ (M.f x)
  let b := chartAt ℂ (u (M.f x))
  let A := M.f.toOpenPartialHomeomorph.trans a
  let B := (M.f.trans u).toOpenPartialHomeomorph.trans b
  have ha : OrientedChart A := (marking_iff _).mp M.orientation a (chart_mem_atlas _ _)
  have hb : OrientedChart B := (marking_iff _).mp pos b (chart_mem_atlas _ _)
  have ax : x ∈ A.source := ⟨trivial,mem_chart_source _ _⟩
  have bx : x ∈ B.source := ⟨trivial,mem_chart_source _ _⟩
  obtain ⟨r,rx,off,eq⟩ := match_oriented_charts ha hb ax bx op xu
  let v := M.f.symm.trans (r.trans (M.f.trans u))
  have vx : v (M.f x) = u (M.f x) := by
    change u (M.f (r (M.f.symm (M.f x)))) = _
    rw [M.f.symm_apply_apply,rx]
  refine ⟨v,vx,?_,?_⟩
  · intro y hy
    have t : Tendsto M.f.symm (𝓝 (M.f y)) (𝓝 y) := by
      simpa only [M.f.symm_apply_apply] using
        (M.f.symm.continuous.continuousAt (x := M.f y)).tendsto
    filter_upwards [t.eventually (off y hy)] with w hw
    change r (M.f.symm w) = M.f.symm w at hw
    change u (M.f (r (M.f.symm w))) = u w
    rw [hw,M.f.apply_symm_apply]
  · unfold PositiveC1At
    rw [vx]
    have ht : ChartPositive (fun w => w + (B x - A x)) (A x) :=
      ChartPositive.of_analytic (analyticAt_id.add analyticAt_const) univ_mem
        (fun _ _ _ _ h => add_right_cancel h)
    exact ht.congr eq

variable [CompactSpace S]

/-- A finite set of germs can be straightened simultaneously without moving
the points or changing the marking class relative to them. The old map is
unchanged on a neighborhood of the complement of U. -/
theorem smooth_marking_near_finite
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    (u : M.X ≃ₜ N.X) (pos : IsOrientationPreservingMarking (M.f.trans u))
    {R U : Set S} (fin : R.Finite) (op : IsOpen U) (sub : R ⊆ U) :
    ∃ v : M.X ≃ₜ N.X,
      SurfaceIsotopicRel (M.f.trans v).toContinuousMap (M.f.trans u).toContinuousMap R ∧
      (∀ y ∉ U, v =ᶠ[𝓝 (M.f y)] u) ∧ ∀ x ∈ R, PositiveC1At v (M.f x) := by
  obtain ⟨V,nh,stable⟩ := marking_stability M ft R fin
  suffices h : ∀ Q : Set S, Q.Finite → Q ⊆ R →
      ∃ v : M.X ≃ₜ N.X,
        SurfaceIsotopicRel (M.f.trans v).toContinuousMap (M.f.trans u).toContinuousMap R ∧
        (∀ y ∉ U, v =ᶠ[𝓝 (M.f y)] u) ∧ ∀ x ∈ Q, PositiveC1At v (M.f x) from
    h R fin Subset.rfl
  intro Q fq
  induction Q, fq using Set.Finite.induction_on with
  | empty =>
    intro _
    exact ⟨u,⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => (M.f.trans u).isHomeomorph⟩,
      fun _ _ => .rfl,fun _ h => h.elim⟩
  | @insert x Q hx _ ih =>
    intro inc
    have qr : Q ⊆ R := (insert_subset_iff.mp inc).2
    obtain ⟨v,iso,old,good⟩ := ih qr
    have pv := Teichmuller.Hubbard.orientation_of_isotopic iso pos
    obtain ⟨W,wo,xw,small⟩ := small_support_mem x nh
    let D := (W ∩ U) ∩ (R \ {x})ᶜ
    have dop : IsOpen D := (wo.inter op).inter fin.sdiff.isClosed.isOpen_compl
    have xd : x ∈ D := ⟨⟨xw,sub (insert_subset_iff.mp inc).1⟩,fun h => h.2 rfl⟩
    obtain ⟨w,wx,away,c⟩ := smooth_marking_at (M := M) (N := N) v pv dop xd
    let a := M.f.trans v
    let b := M.f.trans w
    let g := b.trans a.symm
    have off (y : S) (hy : y ∉ D) : g y = y :=
      a.symm_apply_eq.mpr (away y hy).self_of_nhds
    have near : g.toContinuousMap ∈ V :=
      small _ (fun y hy => off y (fun hy' => hy hy'.1.1))
    have fix (y : S) (hy : y ∈ R) : g y = y := by
      by_cases e : y = x
      · subst y
        exact a.symm_apply_eq.mpr wx
      · exact off y (fun h => h.2 ⟨hy,e⟩)
    have step := (stable g near fix).postcomp a
    rw [show a.toContinuousMap.comp g.toContinuousMap = b.toContinuousMap from
      ContinuousMap.ext fun y => a.apply_symm_apply (b y)] at step
    refine ⟨w,step.trans iso,fun y hy => (away y (fun h => hy h.1.2)).trans (old y hy),?_⟩
    intro y hy
    rcases hy with rfl|hy
    · exact c
    · exact (good y hy).congr (away y (fun h => h.2
        ⟨qr hy,fun e => hx ((show y = x from e) ▸ hy)⟩))

/-- Straighten the germs at an arbitrary finite set R, for example all
vertices of a cellular decomposition containing the marked points. -/
theorem relative_smoothing_near_finite (M N : MarkedRiemannSurface S P)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    {R U : Set S} (fin : R.Finite) (op : IsOpen U) (sub : R ⊆ U) :
    ∃ v : M.X ≃ₜ N.X, SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap R ∧
      (∀ y ∉ U, v (M.f y) = N.f y) ∧
      ∃ O : Set M.X, IsOpen O ∧ M.f '' R ⊆ O ∧ ∀ x ∈ O, PositiveC1At v x := by
  let u := M.f.symm.trans N.f
  have eq : M.f.trans u = N.f := by
    ext y
    change N.f (M.f.symm (M.f y)) = N.f y
    rw [M.f.symm_apply_apply]
  have pos : IsOrientationPreservingMarking (M.f.trans u) := by rw [eq]; exact N.orientation
  obtain ⟨v,iso,off,good⟩ := smooth_marking_near_finite
    (M := M) (N := N) ft u pos fin op sub
  rw [eq] at iso
  refine ⟨v,iso,fun y hy => (off y hy).self_of_nhds.trans ?_,
    _,isOpen_positiveC1At v,?_,fun _ h => h⟩
  · exact DFunLike.congr_fun eq y
  · rintro _ ⟨x,hx,rfl⟩
    exact good x hx

/-- In any finite type and for any finite marking, a representative in the
given relative class is positive C¹ throughout an open set containing every
marked point. It agrees with the original change of markings off U. -/
theorem relative_smoothing_near_marks (M N : MarkedRiemannSurface S P) (fin : P.Finite)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    {U : Set S} (op : IsOpen U) (sub : P ⊆ U) :
    ∃ v : M.X ≃ₜ N.X, SurfaceIsotopicRel (M.f.trans v).toContinuousMap N.f.toContinuousMap P ∧
      (∀ y ∉ U, v (M.f y) = N.f y) ∧
      ∃ O : Set M.X, IsOpen O ∧ M.f '' P ⊆ O ∧ ∀ x ∈ O, PositiveC1At v x :=
  relative_smoothing_near_finite M N ft fin op sub

end Teichmuller.Gardiner
end
