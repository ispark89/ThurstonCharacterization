/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.EndExtension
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

theorem local_factor (fin : P.Finite) {η : tensors M.X} (sm : ‖η‖ < 1)
    (fix : EqOn (H.motion η) id (closure lowerDomain)) (g : M.X ≃ₜ M.X)
    (comm : ∀ z ∈ halfPlane, g (H.projection z) = H.projection (H.motion η z))
    {x : M.X} (hx : x ∉ M.f '' P) :
    let a := chartAt ℂ x
    let u := planeSolution (coefficientAt (asBall η) x)
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ a.symm ∘ u.symm) (u (a x)) := by
  let a := chartAt ℂ x
  let u := planeSolution (coefficientAt (asBall η) x)
  let p := localParam x
  have m : x ∈ a.source := mem_chart_source _ _
  have n : p.f (a x) ∉ M.f '' P := by
    change a.symm (a x) ∉ _
    rwa [a.left_inv m]
  obtain ⟨l,b⟩ := H.has_lift fin p (x := a x) (a.map_source m) n
  obtain ⟨U,s,o,t⟩ := _root_.mem_nhds_iff.mp b.near
  change ∀ ⦃y⦄, y ∈ U → H.LiftAt p y l at s
  have sub : U ⊆ p.U := fun _ h => (s h).mem
  have maps : MapsTo l U halfPlane := fun _ h => (s h).up
  have hol : DifferentiableOn ℂ l U := fun _ h => (s h).hol.differentiableAt.differentiableWithinAt
  have lift : EqOn (H.projection ∘ l) p.f U := fun _ h => (s h).proj.eq_of_nhds
  have inj : InjOn l U := by
    intro z hz w hw e
    apply a.symm.injOn (sub hz) (sub hw)
    exact (lift hz).symm.trans ((congrArg H.projection e).trans (lift hw))
  let μ := coefficientAt (asBall η) x
  let ν := H.parameters.liftDisk η sm
  have eq : ∀ᵐ z : ℂ, z ∈ U → μ.val z = ν.val (l z) * conj (deriv l z) / deriv l z := by
    filter_upwards [H.parameters.inverse_branch_compat η p o sub hol inj maps lift] with z h hz
    have d := Surface.SphereQuadratic.derivative_of_injective (s hz).hol (o.mem_nhds hz) inj
    have e := h hz
    rw [Complex.ofReal_pow,← Complex.conj_mul'] at e
    change (asBall η).val p z = H.parameters.lift η (l z) * _ / _
    rw [asBall_val sm]
    apply (mul_right_cancel₀ (pow_ne_zero 2 d))
    rw [← e]
    field_simp
  let k := H.motion η ∘ l ∘ u.symm
  have dh : DifferentiableOn ℂ k (u '' U) := affine_change (μ := μ) (ν := ν) o hol inj eq
  have nb := (u.isOpenMap U o).mem_nhds (mem_image_of_mem u t)
  have up : k (u (a x)) ∈ halfPlane := by
    unfold k
    simp only [comp_apply,u.symm_apply_apply]
    exact (H.motion_upper sm fix _).mpr b.up
  have op : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_im
  have d := (H.projection_holomorphic.mdifferentiableAt (op.mem_nhds up)).comp (u (a x))
    (mdifferentiableAt_iff_differentiableAt.mpr (dh.differentiableAt nb))
  apply d.congr_of_eventuallyEq
  filter_upwards [nb] with y hy
  obtain ⟨v,hv,rfl⟩ := hy
  change g (a.symm (u.symm (u v))) = H.projection (H.motion η (l (u.symm (u v))))
  rw [u.symm_apply_apply,← comm _ (maps hv)]
  exact congrArg g (lift hv).symm

theorem descended_solves (fin : P.Finite) {η : tensors M.X} (sm : ‖η‖ < 1)
    (fix : EqOn (H.motion η) id (closure lowerDomain)) (g : M.X ≃ₜ M.X)
    (comm : ∀ z ∈ halfPlane, g (H.projection z) = H.projection (H.motion η z)) :
    Solves (asBall η) g := by
  let R := deformation M η
  let v := M.f.symm.trans R.f
  let h := v.symm.trans g
  have hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h : R.X → M.X) := by
    apply RiemannSurface.Cylinders.extend_regular (R := (id : M.X → M.X)) mdifferentiable_id
      (fun y => finite_singleton y) v h.continuous
    filter_upwards [(fin.image M.f).compl_mem_cofinite] with x hx _
    let a := chartAt ℂ x
    let u := planeSolution (coefficientAt (asBall η) x)
    have loc := H.local_factor fin sm fix g comm hx
    let c := chartAt ℂ (v x)
    have ce : (v x : R.X) = (show R.X from x) := M.f.apply_symm_apply x
    have mc : v x ∈ c.source := mem_chart_source _ _
    let : IsManifold 𝓘(ℂ) 1 R.X := IsManifold.of_le (n := ω) le_top
    have dc := mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ (v x)) mc
    have ec : c (v x) = u (a x) := by
      unfold c
      rw [ce]
      rfl
    have dh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h ∘ c.symm) (c (v x)) := by
      rw [ec]
      have ee : h ∘ c.symm = g ∘ a.symm ∘ u.symm := by
        funext z
        unfold c
        rw [ce]
        change g (M.f (M.f.symm (a.symm (u.symm z)))) = _
        rw [M.f.apply_symm_apply]
        rfl
      rw [ee]
      exact loc
    apply (dh.comp (v x) dc).congr_of_eventuallyEq
    filter_upwards [c.open_source.eventually_mem mc] with y hy
    exact congrArg h (c.left_inv hy).symm
  have e : v.trans h = g := by ext1 x; exact congrArg g (v.symm_apply_apply x)
  rw [← e]
  exact (deformation_solves M η).postcomp_holomorphic h hol

end HyperbolicMotionData
end Teichmuller.Gardiner
end
