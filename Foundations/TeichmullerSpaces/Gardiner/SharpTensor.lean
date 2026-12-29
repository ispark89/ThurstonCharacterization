/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.QCTensor
public import Foundations.Quasiconformal.Rings.SharpPlanar
public import Foundations.Quasiconformal.Tensor.SharpDilatation

@[expose] public section
open Surface Surface.FiniteType Quasiconformal.Rings Set MeasureTheory Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Weyl
variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

/-- The exact ring bound gives the exact essential Beltrami bound.
This is the quantitative counterpart of fixed_tensor, and uses the
previously proved sharp planar estimate. -/
theorem fixed_tensor_sharp (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (u : X ≃ₜ Z) (orient : IsOrientationPreservingMarking (b.trans u))
    {K : ℝ} (q : RingQC K u) :
    ∃ m : Ball X, ‖m.val‖ ≤ (K-1)/(K+1) ∧ Solves m u := by
  let k := (K-1)/(K+1)
  have kp : 0 < K+1 := by linarith [q.1]
  have kn : 0 ≤ k := div_nonneg (sub_nonneg.mpr q.1) kp.le
  have kl : k < 1 := (div_lt_iff₀ kp).mpr (by linarith)
  apply fixed_tensor_of_preferred_bounds u q kn kl
  intro x y
  let a := chartAt ℂ x
  let d := chartAt ℂ y
  let V := a.target ∩ (u ∘ a.symm) ⁻¹' d.source
  have op : IsOpen V := (u.continuous.comp_continuousOn a.symm.continuousOn).isOpen_inter_preimage
    a.open_target d.open_source
  have da : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a.symm a.target := (localParam x).hol
  obtain ⟨r,c,i⟩ := q.patch (da.mono (show V ⊆ a.target from inter_subset_left))
    (a.symm.injOn.mono inter_subset_left) y (fun _ h => h.2)
  filter_upwards [(r.admissible op c i).2.1] with z dz hx hy
  have zv : z ∈ V := ⟨hx,hy⟩
  refine ⟨dz zv,r.sharp_ratio op c i z zv (dz zv) ?_⟩
  exact (orientation_jac ((op.eventually_mem zv).mono fun _ h => c.continuousAt
    (op.mem_nhds h))).2 (preferred_orientation b pos u orient x y z hx hy)

end Quasiconformal.Tensor
