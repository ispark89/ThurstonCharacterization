/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmallSchwarzian
@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

namespace HyperbolicMotionData
variable (H : HyperbolicMotionData M)
open Surface.Beltrami
open Quasiconformal.AhlforsBers (actualSolution)

set_option maxHeartbeats 600000 in
theorem bers_bound : ∀ᶠ η : tensors M.X in 𝓝 0, ∀ z ∈ lowerDomain,
    z.im^2 * ‖H.bers η z‖ ≤ 288 := by
  obtain ⟨δ,dp,dl,bd⟩ := small_circle
  filter_upwards [ball_mem_nhds (0 : tensors M.X) dp] with η hη
  have small := mem_ball_zero_iff.mp hη
  have sm := small.trans dl
  intro z hz
  have neg : z.im < 0 := hz
  let r := -z.im/2
  have rp : 0 < r := by unfold r; linarith
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast rp.ne'
  let μ := H.parameters.liftDisk η sm
  obtain ⟨ν,a,b,le,na,eq⟩ := rescale_solution μ z rp
  have vs := le.trans_lt ((H.parameters.lift_contracts η).trans_lt small)
  let l (x : ℂ) := (r:ℂ)*x+z
  let k (x : ℂ) := a*x+b
  have e : actualSolution ν = k ∘ (H.motion η ∘ l) := funext eq
  have al (x : ℂ) : AnalyticAt ℂ l x := by unfold l; fun_prop
  have ak (x : ℂ) : AnalyticAt ℂ k x := by unfold k; fun_prop
  have hol (x : ℂ) (hx : x ∈ closedBall (0:ℂ) 1) : AnalyticAt ℂ (actualSolution ν) x := by
    have y : x.im ≤ 1 := (le_abs_self _).trans ((Complex.abs_im_le_norm x).trans
      (mem_closedBall_zero_iff.mp hx))
    have m : l x ∈ lowerDomain := by
      change ((r:ℂ)*x+z).im < 0
      simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      linarith [mul_le_mul_of_nonneg_left y rp.le,show r = -z.im/2 from rfl]
    rw [e]
    exact (ak _).comp (((H.motion_lower η sm).analyticAt (lower_open.mem_nhds m)).comp (al x))
  have est := schwarz_unit hol (bd ν vs)
  have l0 : l 0 = z := by simp [l]
  have az := (H.motion_lower η sm).analyticAt (lower_open.mem_nhds hz)
  have af : AnalyticAt ℂ (H.motion η) (l 0) := l0.symm ▸ az
  have dn : deriv (H.motion η) (l 0) ≠ 0 := by rw [l0]; exact H.motion_lower_deriv_ne η sm hz
  have ld : deriv l 0 = (r:ℂ) := by simp [l]
  have nd : deriv l 0 ≠ 0 := ld.symm ▸ nr
  have comp : deriv (H.motion η ∘ l) 0 ≠ 0 := by
    rw [deriv_comp _ af.differentiableAt (al 0).differentiableAt]
    exact mul_ne_zero dn nd
  have kd : deriv k ((H.motion η ∘ l) 0) ≠ 0 := by simpa [k] using na
  rw [e,schwarz_comp (af.comp (al 0)) (ak _) comp kd,
    schwarz_comp (al 0) af nd dn,show schwarz k _ = 0 from schwarz_affine _ _ _,
    show schwarz l 0 = 0 from schwarz_affine _ _ _,zero_mul,zero_add,add_zero,l0,ld,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at est
  change ‖H.bers η z‖ * r^2 ≤ 72 at est
  unfold r at est
  linarith

theorem weill_bound : ∀ᶠ η : tensors M.X in 𝓝 0, ∀ z ∈ Collar.halfPlane,
    ‖Weill.aw (H.bers η) z‖ ≤ 576 := by
  filter_upwards [H.bers_bound] with η h
  intro z hz
  have p : 0 < z.im := hz
  have e := h (conj z) (by simp [lowerDomain,p])
  rw [Complex.conj_im,neg_sq] at e
  rw [Weill.aw_norm]
  linarith

/-- A bounded planar coefficient supported on the upper half-plane.
The transformation rule is pointwise for the indicated representative. -/
theorem weill_coefficient : ∀ᶠ η : tensors M.X in 𝓝 0,
    ∃ ν : Coeff, ‖ν‖ ≤ 576 ∧
      (ν : ℂ → ℂ) =ᵐ[volume] Collar.halfPlane.indicator (Weill.aw (H.bers η)) ∧
      ∀ h : ℂ → ℂ, RealMobius h → EqOn (H.projection ∘ h) H.projection Collar.halfPlane →
        ∀ z ∈ Collar.halfPlane, Weill.aw (H.bers η) z =
          Weill.aw (H.bers η) (h z) * conj (deriv h z) / deriv h z := by
  filter_upwards [H.weill_bound,ball_mem_nhds (0 : tensors M.X) zero_lt_one] with η bd hη
  have sm := mem_ball_zero_iff.mp hη
  have op : IsOpen Collar.halfPlane := isOpen_lt continuous_const Complex.continuous_im
  have co : ContinuousOn (Weill.aw (H.bers η)) Collar.halfPlane := by
    have sub : MapsTo (conj : ℂ → ℂ) Collar.halfPlane lowerDomain := by
      intro z hz
      simp [lowerDomain,show 0 < z.im from hz]
    exact (by fun_prop : Continuous (fun z : ℂ => -2*z.im^2)).continuousOn.smul
      ((H.bers_holomorphic_lower sm).continuousOn.comp (by fun_prop) sub)
  let g := Collar.halfPlane.indicator (Weill.aw (H.bers η))
  have ms : AEMeasurable g volume := (aemeasurable_indicator_iff op.measurableSet).mpr (co.aemeasurable op.measurableSet)
  have b : ∀ᵐ z : ℂ, ‖g z‖ ≤ 576 := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ Collar.halfPlane
    · rw [show g z = _ from indicator_of_mem hz (Weill.aw (H.bers η))]
      exact bd z hz
    · rw [show g z = 0 from indicator_of_notMem hz _]
      norm_num
  have lp : MemLp g ⊤ volume := memLp_top_of_bound ms.aestronglyMeasurable _ b
  refine ⟨lp.toLp g,?_,lp.coeFn_toLp,fun _ r d _ hz => H.weill_automorphic sm r d hz⟩
  apply Lp.norm_le_of_ae_bound_top (by norm_num : (0:ℝ) ≤ 576)
  filter_upwards [lp.coeFn_toLp,b] with z hz u using hz.symm ▸ u

end HyperbolicMotionData
end Teichmuller.Gardiner
end
