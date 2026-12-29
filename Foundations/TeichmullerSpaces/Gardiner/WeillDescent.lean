/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.ParameterLift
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
open Surface.Beltrami

theorem readParam_measurable {η : tensors M.X} (sm : ‖η‖ < 1) (p : Param M.X) :
    Measurable (H.readParam η p) := by
  classical
  let F := H.readParam η p
  let U := {x | F x ≠ 0}
  have c (x : ℂ) (hx : x ∈ U) : ContinuousAt F x := by
    change H.readParam η p x ≠ 0 at hx
    unfold readParam at hx
    split at hx
    next h =>
      let l := h.choose
      have a : H.LiftAt p x l := h.choose_spec
      have n : deriv l x ≠ 0 := by
        intro m
        apply hx
        change H.readLift η l x = 0
        simp [readLift,m]
      have t : ContinuousAt (H.readLift η l) x := by
        have up : 0 < (l x).im := a.up
        have b := ((H.bers_holomorphic_lower sm).continuousOn.continuousAt
          (lower_open.mem_nhds (show conj (l x) ∈ lowerDomain by simp [lowerDomain,up])))
        have d := a.hol.deriv.continuousAt
        have cl := a.hol.continuousAt
        have u : ContinuousAt (fun y => H.bers η (conj (l y))) x :=
          b.comp (f := fun y => conj (l y)) (by fun_prop)
        unfold readLift Weill.aw
        have v : ContinuousAt (fun y => -2*(l y).im^2) x := by fun_prop
        have w : ContinuousAt (fun y => conj (deriv l y)) x := by fun_prop
        exact ((v.smul u).mul w).div d n
      exact t.congr (a.near.mono fun y hy => (H.readParam_eq sm hy).symm)
    next => exact (hx rfl).elim
  have op : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx => (c x hx).eventually_ne hx
  have co : ContinuousOn F U := fun x hx => (c x hx).continuousWithinAt
  have e : U.piecewise F (fun _ => 0) = F := by
    funext x
    by_cases h : F x = 0 <;> simp [U,h]
  rw [← show F = H.readParam η p from rfl,← e]
  exact co.measurable_piecewise continuousOn_const op.measurableSet

theorem weill_tensor (fin : P.Finite) {η : tensors M.X} (sm : ‖η‖ < 1)
    (bd : ∀ z ∈ halfPlane, ‖Weill.aw (H.bers η) z‖ ≤ 576) :
    ∃ ξ : tensors M.X, ‖ξ‖ ≤ 576 ∧
      H.parameters.lift ξ =ᵐ[volume.restrict halfPlane] Weill.aw (H.bers η) := by
  have aux (p : Param M.X) : ∀ᵐ x : ℂ, x ∈ p.U → ‖H.readParam η p x‖ ≤ 576 := by
    apply Eventually.of_forall
    intro x _
    unfold readParam
    split
    next h =>
      let l := h.choose
      have a : H.LiftAt p x l := h.choose_spec
      change ‖H.readLift η l x‖ ≤ _
      rw [readLift,norm_div,norm_mul,Complex.norm_conj]
      by_cases n : deriv l x = 0
      · simp [n]
      rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr n)]
      exact bd _ a.up
    next => norm_num
  choose a n off eq using fun p => bounded_extension p.op (H.readParam_measurable sm p)
    (by norm_num : (0:ℝ) ≤ 576) (aux p)
  let m : Ambient M.X := BoundedContinuousFunction.ofNormedAddCommGroup a
    continuous_of_discreteTopology 576 n
  have cm : Compatible m := by
    refine ⟨off,?_⟩
    intro p r D op sub h dh range comp
    have finite (x : ℂ) : (D ∩ h ⁻¹' {x}).Finite := by
      apply (p.fin (r.f x)).subset
      rintro z ⟨hz,he⟩
      exact ⟨sub hz,(comp hz).trans (congrArg r.f (show h z = x from he))⟩
    filter_upwards [regular_ae op dh finite,eq p,
      ae_preimage_on_regular h (ae_iff.mp (eq r))] with z reg ep pull hz
    have an := dh.analyticAt (op.mem_nhds hz)
    have er := not_not.mp (pull ⟨_,an.hasStrictDerivAt,reg hz⟩)
    change a p z = a r (h z) * _ / _
    rw [ep (sub hz),er (range hz)]
    exact H.readParam_chain fin sm (sub hz) (range hz) an
      (eventually_of_mem (op.mem_nhds hz) fun _ hw => comp hw)
  let ξ : tensors M.X := ⟨m,cm⟩
  refine ⟨ξ,(BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ) ≤ 576)).mpr n,?_⟩
  have op : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_im
  have test (i : ℕ) : ∀ᵐ x : ℂ, x ∈ (H.parameters.param i).U →
      H.parameters.lift ξ x = Weill.aw (H.bers η) x := by
    let p := H.parameters.param i
    filter_upwards [(H.parameters.lift_matches ξ).2 i,eq p] with x e b hx
    have u : H.LiftAt p x id := ⟨hx,H.parameters.subset i hx,analyticAt_id,
      eventually_of_mem (p.op.mem_nhds hx) fun _ hy => (H.parameters.agrees i hy).symm⟩
    change H.parameters.liftFun ξ x = _
    rw [e hx]
    change a p x = _
    rw [b hx,H.readParam_eq sm u]
    simp [readLift]
  filter_upwards [ae_restrict_mem op.measurableSet,ae_restrict_of_ae (ae_all_iff.mpr test)]
    with x hx all
  obtain ⟨i,hi⟩ := mem_iUnion.mp (H.parameters.cover hx)
  exact all i hi

theorem weill_lifts (fin : P.Finite) : H.WeillLifts := by
  filter_upwards [H.weill_bound,ball_mem_nhds (0 : tensors M.X) zero_lt_one] with η bd hη
  obtain ⟨ξ,_,e⟩ := H.weill_tensor fin (mem_ball_zero_iff.mp hη) bd
  exact ⟨ξ,e⟩

theorem recovery (fin : P.Finite) : H.Recovery :=
  H.recovery_of_weill (H.weill_lifts fin)

theorem existence_of_descent [CompactSpace S] (N : MarkedRiemannSurface S P)
    (fin : P.Finite) (neg : Negative S P) (desc : H.Descent) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  let : CompactSpace M.X := M.f.compactSpace
  obtain ⟨A,cov⟩ := PreferredPacking.exists_cover (X := M.X)
  exact H.existence_of_recovery N fin neg A cov (H.recovery fin) desc

end HyperbolicMotionData
end Teichmuller.Gardiner
end
