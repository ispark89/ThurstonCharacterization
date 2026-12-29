/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.CoverPullback

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor Surface.Beltrami
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
  UniformizedSurface.topology UniformizedSurface.charted
  UniformizedSurface.hausdorff UniformizedSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {M : MarkedRiemannSurface S P}

def uniformizedProjection (A : UniformizedSurface P) (M : MarkedRiemannSurface S P)
    (C : Collar.Cover A.X) : ℂ → M.X :=
  (M.f ∘ fun z : A.X => (A.mark z).val) ∘ C.proj

omit [CompactSpace S] in
theorem hyperbolic_parameters (A : UniformizedSurface P) (C : Collar.Cover A.X)
    (hol : A.Conformal M) :
    Nonempty (CoverParameters Collar.halfPlane (uniformizedProjection A M C)) := by
  have op : IsOpen Collar.halfPlane := isOpen_lt continuous_const Complex.continuous_im
  have proj : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (uniformizedProjection A M C) Collar.halfPlane :=
    hol.comp_mdifferentiableOn C.holomorphic
  apply cover_parameters_of_local _ proj
  intro z hz
  obtain ⟨V,vo,vm,vi⟩ := C.covering.isLocalHomeomorph.isLocallyInjective ⟨z,hz⟩
  refine ⟨Subtype.val '' V,op.isOpenMap_subtypeVal _ vo,⟨⟨z,hz⟩,vm,rfl⟩,
    (fun _ ⟨v,_,e⟩ => e ▸ v.property),?_⟩
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ e
  apply congrArg Subtype.val (vi hv hw _)
  exact A.mark.injective (Subtype.ext (M.f.injective e))

/-- The uniformization and the planar coefficient lift on every marked
surface of negative Euler characteristic. The lift is zero on the
opposite half-plane, as required for the Bers construction. -/
structure HyperbolicMotionData (M : MarkedRiemannSurface S P) where
  model : UniformizedSurface P
  conformal : model.Conformal M
  cover : Collar.Cover model.X
  parameters : CoverParameters Collar.halfPlane (uniformizedProjection model M cover)

theorem hyperbolic_motion_exists (fin : P.Finite) (neg : Negative S P) :
    Nonempty (HyperbolicMotionData M) := by
  obtain ⟨A,hol,⟨C⟩⟩ := External.hyperbolic_uniformization fin neg M
  obtain ⟨data⟩ := hyperbolic_parameters A C hol
  exact ⟨⟨A,hol,C,data⟩⟩

namespace HyperbolicMotionData
omit [CompactSpace S]
variable (H : HyperbolicMotionData M)
open Quasiconformal.AhlforsBers (actualSolution)

def motion (η : tensors M.X) (z : ℂ) : ℂ :=
  actualSolution (H.parameters.lift η) z

theorem motion_analytic (η : tensors M.X) (small : ‖η‖ < 1) (z : ℂ) :
    AnalyticAt ℂ (fun v : tensors M.X => H.motion v z) η :=
  H.parameters.lift_motion_analytic η small z

theorem motion_derivative (η : tensors M.X) (z : ℂ) :
    fderiv ℂ (fun v : tensors M.X => H.motion v z) 0 η =
      rayVelocity (H.parameters.lift η) z :=
  H.parameters.lift_motion_derivative η z

theorem motion_lower (η : tensors M.X) (small : ‖η‖ < 1) :
    DifferentiableOn ℂ (H.motion η) {z : ℂ | z.im < 0} :=
  H.parameters.lift_holomorphic_off η small (isOpen_lt Complex.continuous_im continuous_const)
    (fun z hz h => (lt_asymm (show z.im < 0 from hz) (show 0 < z.im from h)).elim)

theorem motion_lower_deriv_ne (η : tensors M.X) (small : ‖η‖ < 1)
    {z : ℂ} (hz : z.im < 0) : deriv (H.motion η) z ≠ 0 := by
  have op : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  apply Surface.SphereQuadratic.derivative_of_injective
    ((H.motion_lower η small).analyticAt (op.mem_nhds hz))
    (op.mem_nhds hz)
  exact (planeSolution (H.parameters.liftDisk η small)).injective.injOn

end HyperbolicMotionData
end Teichmuller.Gardiner
end
