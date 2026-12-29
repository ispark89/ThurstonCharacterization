/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.PlanePatch
public import Foundations.Quasiconformal.Tensor.SphereBase
@[expose] public section

/-! # Transition between two affine solutions on a conformal overlap -/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere OnePoint ComplexConjugate
noncomputable section
namespace Surface.Beltrami

/-- If two coefficients satisfy the tensor rule, their normalized solutions
conjugate the overlap to a holomorphic coordinate change. -/
theorem affine_change {μ ν : Disk} {D : Set ℂ} {h : ℂ → ℂ} (op : IsOpen D)
    (hol : DifferentiableOn ℂ h D) (inj : Set.InjOn h D)
    (eq : ∀ᵐ z : ℂ, z ∈ D → μ.val z = ν.val (h z) * conj (deriv h z) / deriv h z) :
    DifferentiableOn ℂ (planeSolution ν ∘ h ∘ (planeSolution μ).symm) (planeSolution μ '' D) := by
  obtain ⟨_,qf,cf,if'⟩ := plane_patch ν hol inj
  obtain ⟨_,qg,cg,ig⟩ := plane_patch μ (D := D) differentiableOn_id (injOn_id _)
  let w := planeSolution ν ∘ h ∘ (planeSolution μ).symm
  have comp : EqOn (w ∘ planeSolution μ) (planeSolution ν ∘ h) D := fun z _ => by simp [w]
  have fin (x : ℂ) : (D ∩ h ⁻¹' {x}).Finite := by
    apply Set.Subsingleton.finite
    rintro z ⟨zd,ez⟩ y ⟨yd,ey⟩
    exact inj zd yd ((show h z = x from ez).trans (show h y = x from ey).symm)
  rintro _ ⟨z,hz,rfl⟩
  apply DifferentiableAt.differentiableWithinAt
  apply External.planar_weyl op qf cf if' qg cg ig comp (μ := μ.val) _ z hz
  filter_upwards [eq, (solves μ).2, ae_bound μ.val, Quasiconformal.Tensor.regular_ae op hol fin,
    ae_preimage_on_regular h (ae_iff.mp (solves ν).2)] with x ex sx bx reg good hx
  have n := reg hx
  have hd := (hol.analyticAt (op.mem_nhds hx)).hasStrictDerivAt
  have sy := not_not.mp (good ⟨_,hd,n⟩)
  have d1 : HasFDerivAt h (Quasiconformal.Tensor.scale (deriv h x)) x :=
    hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have dc := sy.1.hasFDerivAt.comp x d1
  refine ⟨bx.trans_lt (mem_ball_zero_iff.mp μ.property),dc.differentiableAt,?_,sx⟩
  change dbar (fderiv ℝ (affine (solution ν).val ∘ h) x) =
    μ.val x * dz (fderiv ℝ (affine (solution ν).val ∘ h) x)
  rw [dc.fderiv, ex hx]
  have v := Quasiconformal.Tensor.change_coordinates _ _ 1 _ n sy.2
  have e : Quasiconformal.Tensor.scale 1 = ContinuousLinearMap.id ℝ ℂ :=
    ContinuousLinearMap.ext fun y => show y * 1 = y from mul_one y
  rw [e] at v
  exact v

end Surface.Beltrami
end
