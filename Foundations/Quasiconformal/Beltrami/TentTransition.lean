/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.PlaneSolution
public import Foundations.SurfaceTopology.Isotopy.TentEstimate
public import Foundations.Quasiconformal.Tensor.QCTensor
public import Foundations.Quasiconformal.Weyl.PlanarWeyl

@[expose] public section
open RiemannSurface.Cylinders
/-! # Conformal comparison for a finite tent deformation

Work on the open affine locus of the original marking. The Lipschitz
estimate for the tent perturbation controls the difference energy needed
for Weyl factorization. The two omitted points are removable. -/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Beltrami


/-- Solving the Beltrami equation of a tent perturbation gives a map
differing from the perturbation by a holomorphic change of target. -/
theorem tent_transition {ι : Type} [Fintype ι] (g : Y ≃ₜ Y) {K : ℝ}
    (qg : SphereQuadratic.RingQC K g) (p : ι → ℂ) {R : ℝ} (hr : 0 < R)
    {d : ι → ℂ} (sm : Tent.size d < R) (μ : Disk)
    (eq : ∀ᵐ z, dbar (fderiv ℝ (Tent.plane p R d ∘ affine g) z) =
      μ.val z * dz (fderiv ℝ (Tent.plane p R d ∘ affine g) z)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((solution μ).val.symm.trans (g.trans (Tent.maps p R d))) := by
  let v := (solution μ).val
  let G := v.symm.trans (g.trans (Tent.maps p R d))
  let w := south ∘ G ∘ south.symm
  have hv (z : ℂ) : v ↑z ∈ south.source := finite_image (normalized μ).2.2 z
  have ev (z : ℂ) (hz : z ∈ finitePlane g) :
      G (v ↑z) = ((Tent.plane p R d (affine g z)) : Y) := by
    change Tent.maps p R d (g (v.symm (v ↑z))) = _
    rw [v.symm_apply_apply,← Tent.affine p sm]
    have h : g ↑z ∈ south.source := by rw [south_source]; exact hz
    exact congrArg (Tent.maps p R d) (south.left_inv h).symm
  have comp : EqOn (w ∘ planeSolution μ) (Tent.plane p R d ∘ affine g) (finitePlane g) := by
    intro z hz
    change south (G (south.symm (south (v ↑z)))) = _
    rw [south.left_inv (hv z),ev z hz,south_coe]
    rfl
  have op := finite_open g
  have hf := Tent.post_admissible op (finite_admissible g qg) p hr d
  obtain ⟨_,qv⟩ := (solves μ).1
  have hg : Weyl.Admissible (finitePlane g) (planeSolution μ) :=
    affine_admissible v qv op (fun z _ => hv z)
  have hol : ∀ z ∈ finitePlane g, DifferentiableAt ℂ w (planeSolution μ z) := by
    apply Weyl.factor op hf hg (planeSolution μ).injective.injOn
      (fun {s} os _ => (planeSolution μ).isOpenMap s os) comp (μ := μ.val)
    filter_upwards [ae_bound μ.val,eq,(solves μ).2] with z bd ez sz _
    exact ⟨bd.trans_lt (mem_ball_zero_iff.mp μ.property),ez,sz.2⟩
  apply RiemannSurface.Cylinders.extend_regular (R := id) mdifferentiable_id (fun y => finite_singleton y) v G.continuous
  filter_upwards [(finite_singleton (∞ : Y)).eventually_cofinite_notMem,
    (finite_singleton (g.symm ∞)).eventually_cofinite_notMem] with x hx gx _
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
  have hz : z ∈ finitePlane g := fun h => gx (g.eq_symm_apply.mpr h)
  have s : v ↑z ∈ (chartAt ℂ ((0 : ℂ) : Y)).source := by rw [chart_coe]; exact hv z
  have t : G (v ↑z) ∈ (chartAt ℂ ((0 : ℂ) : Y)).source := by
    rw [chart_coe,ev z hz,south_source]
    exact OnePoint.coe_ne_infty _
  apply (inCharts (f := G) (p := ((0 : ℂ) : Y)) (q := ((0 : ℂ) : Y)) s t).mpr
  refine ⟨G.continuous.continuousAt,?_⟩
  rw [chart_coe]
  exact hol z hz

end Surface.Beltrami
end
