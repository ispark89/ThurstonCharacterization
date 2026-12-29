/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.DeckTransitive
@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
attribute [local instance] UniformizedSurface.topology UniformizedSurface.charted
  UniformizedSurface.hausdorff UniformizedSurface.analytic
namespace HyperbolicMotionData
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}
open Collar
variable (H : HyperbolicMotionData M)

structure LiftAt (p : Param M.X) (x : ℂ) (l : ℂ → ℂ) : Prop where
  mem : x ∈ p.U
  up : l x ∈ halfPlane
  hol : AnalyticAt ℂ l x
  proj : H.projection ∘ l =ᶠ[𝓝 x] p.f

theorem LiftAt.near {H : HyperbolicMotionData M} {p : Param M.X} {x : ℂ} {l : ℂ → ℂ}
    (a : H.LiftAt p x l) : ∀ᶠ y in 𝓝 x, H.LiftAt p y l := by
  have op : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [p.op.eventually_mem a.mem,a.hol.continuousAt (op.mem_nhds a.up),
    a.hol.eventually_analyticAt,eventually_eventually_nhds.mpr a.proj] with y hy u d e
  exact ⟨hy,u,d,e⟩

theorem has_lift (fin : P.Finite) (p : Param M.X) {x : ℂ} (hx : x ∈ p.U)
    (reg : p.f x ∉ M.f '' P) : ∃ l, H.LiftAt p x l := by
  let e : Coordinate M.X := ⟨chartAt ℂ (p.f x),chart_mem_atlas _ _⟩
  have m : p.f x ∈ e.val.source := mem_chart_source _ _
  have t : e.val (p.f x) ∈ H.regularTarget e :=
    ⟨e.val.map_source m,by change e.val.symm (e.val (p.f x)) ∉ _; rwa [e.val.left_inv m]⟩
  obtain ⟨U,ι,_,B,u,_,eq,onto⟩ := H.coordinate_sheets fin e _ t
  have n : M.f.symm (p.f x) ∉ P := fun h => reg ⟨_,h,M.f.apply_symm_apply _⟩
  obtain ⟨z,hz,q⟩ := H.cover.onto (H.model.mark.symm ⟨_,n⟩)
  have ze : H.projection z = e.val.symm (e.val (p.f x)) := by
    change M.f (H.model.mark (H.cover.proj z)).val = _
    rw [q,Homeomorph.apply_symm_apply,e.val.left_inv m]
    exact M.f.apply_symm_apply _
  obtain ⟨i,hi⟩ := onto z hz _ u ze
  have g := p.hol.mdifferentiableAt (p.op.mem_nhds hx)
  have nb := g.continuousAt (e.val.open_source.mem_nhds m)
  have a : AnalyticAt ℂ (e.val ∘ p.f) x := by
    let : IsManifold 𝓘(ℂ) 1 M.X := IsManifold.of_le (n := ω) le_top
    apply Thurston.analyticAt_of_eventually_diff
    filter_upwards [nb,p.op.eventually_mem hx] with y hy h
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) e.property hy).comp y
        (p.hol.mdifferentiableAt (p.op.mem_nhds h)))
  refine ⟨B.branch i ∘ (e.val ∘ p.f),hx,B.maps i u,
    ((B.hol i).analyticAt (B.open_base.mem_nhds u)).comp (f := e.val ∘ p.f) a,?_⟩
  filter_upwards [nb,a.continuousAt (B.open_base.mem_nhds u)] with y hy h
  exact (eq i h).trans (e.val.left_inv hy)

theorem projection_inj {x : ℂ} (hx : x ∈ halfPlane) :
    ∃ U ∈ 𝓝 x, InjOn H.projection U := by
  have op : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨V,vo,vm,vi⟩ := H.cover.covering.isLocalHomeomorph.isLocallyInjective ⟨x,hx⟩
  refine ⟨Subtype.val '' V,(op.isOpenMap_subtypeVal _ vo).mem_nhds ⟨_,vm,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ eq
  exact congrArg Subtype.val (vi hv hw (H.model.mark.injective (Subtype.ext (M.f.injective eq))))

theorem RealMobius.regular {h : ℂ → ℂ} (r : RealMobius h) {z : ℂ} (hz : z ∈ halfPlane) :
    AnalyticAt ℂ h z ∧ deriv h z ≠ 0 := by
  cases r with
  | linear a b ha => exact ⟨by fun_prop,by simp [ha.ne']⟩
  | pole a b p hb =>
    have n : z ≠ (p:ℂ) := by
      change 0 < z.im at hz
      intro e
      simp [e] at hz
    refine ⟨pole_analytic _ _ n,?_⟩
    rw [pole_deriv _ _ n]
    exact div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hb.ne)) (pow_ne_zero _ (sub_ne_zero.mpr n))

def readLift (η : tensors M.X) (l : ℂ → ℂ) (x : ℂ) :=
  Weill.aw (H.bers η) (l x) * conj (deriv l x) / deriv l x

theorem readLift_eq {η : tensors M.X} (sm : ‖η‖ < 1)
    {p : Param M.X} {x : ℂ} {l k : ℂ → ℂ} (a : H.LiftAt p x l) (b : H.LiftAt p x k) :
    H.readLift η l x = H.readLift η k x := by
  obtain ⟨h,r,d,e⟩ := H.deck_transitive a.up b.up (a.proj.eq_of_nhds.trans b.proj.eq_of_nhds.symm)
  obtain ⟨an,n⟩ := r.regular b.up
  obtain ⟨U,u,i⟩ := H.projection_inj a.up
  have v : U ∈ 𝓝 (h (k x)) := by rwa [e]
  have op : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_im
  have eq : l =ᶠ[𝓝 x] h ∘ k := by
    filter_upwards [a.hol.continuousAt u,b.hol.continuousAt (an.continuousAt v),
      b.hol.continuousAt (op.mem_nhds b.up),a.proj,b.proj] with y hy my up al bk
    exact i hy my (al.trans (bk.symm.trans (d up).symm))
  unfold readLift
  rw [eq.deriv_eq,deriv_comp x an.differentiableAt b.hol.differentiableAt,
    H.weill_automorphic sm r d b.up,e,map_mul]
  by_cases m : deriv k x = 0
  · simp [m]
  field_simp

open Classical in
def readParam (η : tensors M.X) (p : Param M.X) (x : ℂ) :=
  if a : ∃ l, H.LiftAt p x l then H.readLift η a.choose x else 0

theorem readParam_eq {η : tensors M.X} (sm : ‖η‖ < 1)
    {p : Param M.X} {x : ℂ} {l : ℂ → ℂ} (a : H.LiftAt p x l) :
    H.readParam η p x = H.readLift η l x := by
  unfold readParam
  rw [dite_eq_left (show ∃ l, H.LiftAt p x l from ⟨l,a⟩)]
  exact H.readLift_eq sm (Exists.choose_spec _) a

theorem readParam_chain (fin : P.Finite) {η : tensors M.X} (sm : ‖η‖ < 1)
    {p q : Param M.X} {h : ℂ → ℂ} {x : ℂ} (hx : x ∈ p.U) (hy : h x ∈ q.U)
    (a : AnalyticAt ℂ h x) (eq : p.f =ᶠ[𝓝 x] q.f ∘ h) :
    H.readParam η p x = H.readParam η q (h x) * conj (deriv h x) / deriv h x := by
  by_cases m : q.f (h x) ∈ M.f '' P
  · have mp : p.f x ∈ M.f '' P := eq.eq_of_nhds.symm ▸ m
    have off {s : Param M.X} {t : ℂ} (ms : s.f t ∈ M.f '' P) : H.readParam η s t = 0 := by
      unfold readParam
      apply dite_eq_right
      rintro ⟨l,u⟩
      exact H.projection_regular (l t) (by rw [show H.projection (l t) = s.f t from u.proj.eq_of_nhds]; exact ms)
    rw [off m,off mp,zero_mul,zero_div]
  obtain ⟨l,u⟩ := H.has_lift fin q hy m
  have w : H.LiftAt p x (l ∘ h) :=
    ⟨hx,u.up,u.hol.comp a,(u.proj.comp_tendsto a.continuousAt).trans eq.symm⟩
  rw [H.readParam_eq sm w,H.readParam_eq sm u]
  unfold readLift
  rw [comp_apply,deriv_comp x u.hol.differentiableAt a.differentiableAt,map_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end HyperbolicMotionData
end Teichmuller.Gardiner
end
