/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.WeillCayley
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

theorem bers_holomorphic_lower {μ : tensors M.X} (sm : ‖μ‖ < 1) :
    DifferentiableOn ℂ (H.bers μ) lowerDomain := by
  intro z hz
  have a := (H.motion_lower μ sm).analyticAt (lower_open.mem_nhds hz)
  have nz := H.motion_lower_deriv_ne μ sm hz
  unfold bers
  simp only [show 3 = 2+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
  exact ((a.deriv.deriv.deriv.div a.deriv nz).sub
    (analyticAt_const.mul ((a.deriv.deriv.div a.deriv nz).pow 2))).differentiableAt.differentiableWithinAt

theorem derivative_aw {φ : ℂ → ℂ} (hol : DifferentiableOn ℂ φ lowerDomain)
    (ξ : tensors M.X) (lift : H.parameters.lift ξ =ᵐ[volume.restrict Collar.halfPlane] Weill.aw φ)
    {w : ℂ} (hw : w ∈ lowerDomain) :
    fderiv ℂ (fun v : tensors M.X => H.bers v w) 0 ξ = φ w := by
  rw [H.bers_pairing_cover ξ w hw]
  have eq : (fun z => H.parameters.lift ξ z / (z-w)^4) =ᵐ[volume.restrict Collar.halfPlane]
      (fun z => Weill.aw φ z / (z-w)^4) := by
    filter_upwards [lift] with z hz
    rw [hz]
  rw [integral_congr_ae eq]
  apply Weill.reproduce hol hw
  have i : IntegrableOn (fun z => H.parameters.lift ξ z * bersKernel w z) Collar.halfPlane :=
    (bersKernel_integrable hw).mul_of_top_right ((Lp.memLp (H.parameters.lift ξ)).restrict _)
  simp only [bersKernel,← div_eq_mul_inv] at i
  exact i.congr eq

def WeillLifts : Prop := ∀ᶠ μ : tensors M.X in 𝓝 0, ∃ ξ : tensors M.X,
  H.parameters.lift ξ =ᵐ[volume.restrict Collar.halfPlane] Weill.aw (H.bers μ)

theorem recovery_of_weill (lift : H.WeillLifts) : H.Recovery := by
  have small : ∀ᶠ μ : tensors M.X in 𝓝 0, ‖μ‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [lift,small] with μ h sm
  obtain ⟨ξ,e⟩ := h
  exact ⟨ξ,fun _ hw => (H.derivative_aw (H.bers_holomorphic_lower sm) ξ e hw).symm⟩

theorem existence_of_weill [CompactSpace S] (N : MarkedRiemannSurface S P) (fin : P.Finite)
    (neg : Negative S P) (A : PreferredPacking M.X) (cov : A.Covers)
    (lift : H.WeillLifts) (desc : H.Descent) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h :=
  H.existence_of_recovery N fin neg A cov (H.recovery_of_weill lift) desc

end HyperbolicMotionData
end Teichmuller.Gardiner
end
