/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.DeformedAtlas

@[expose] public section
open Surface Surface.FiniteType
/-! # Holomorphic parameters for the deformed complex structure

The planar solution of any extension of the local coefficient gives a
holomorphic parameter in the deformed surface. The extension can therefore
be chosen simultaneously on disjoint parameter domains.
-/

open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Beltrami

theorem deformed_parameter {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (μ : Ball X) (p : Param X) (inj : InjOn p.f p.U)
    (ν : Surface.Beltrami.Disk) (eq : ∀ᵐ z : ℂ, z ∈ p.U → ν.val z = μ.val p z) :
    let g := p.f
    let U := p.U
    letI := deformedAtlas μ
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ (planeSolution ν).symm) (planeSolution ν '' U) := by
  let u := planeSolution ν
  let f := p.f ∘ u.symm
  have coord (z : ℂ) (hz : z ∈ p.U) :
      ContinuousAt f (u z) ∧ DifferentiableAt ℂ (deformedChart μ (p.f z) ∘ f) (u z) := by
    have cont := (p.hol.mdifferentiableAt (p.op.mem_nhds hz)).continuousAt
    refine ⟨cont.comp_of_eq u.symm.continuous.continuousAt (u.symm_apply_apply z),?_⟩
    let y := p.f z
    let c := chartAt ℂ y
    let D := p.U ∩ p.f ⁻¹' c.source
    let h := c ∘ p.f
    have op : IsOpen D := by
      apply isOpen_iff_mem_nhds.mpr
      intro w hw
      exact inter_mem (p.op.mem_nhds hw.1)
        ((p.hol.mdifferentiableAt (p.op.mem_nhds hw.1)).continuousAt (c.open_source.mem_nhds hw.2))
    have dh : DifferentiableOn ℂ h D := by
      let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
      have dc := mdifferentiable_chart (I := 𝓘(ℂ)) y
      intro w hw
      exact (mdifferentiableAt_iff_differentiableAt.mp
        ((dc.mdifferentiableAt hw.2).comp w (p.hol.mdifferentiableAt (p.op.mem_nhds hw.1)))).differentiableWithinAt
    have hi : InjOn h D := c.injOn.comp (inj.mono inter_subset_left) (fun _ hw => hw.2)
    have ten := μ.property.1.2 p (localParam y) D op inter_subset_left h dh
      (fun _ hw => c.map_source hw.2) (fun _ hw => (c.left_inv hw.2).symm)
    have da := affine_change (μ := ν) (ν := coefficientAt μ y) op dh hi (by
      filter_upwards [eq,ten] with w ew tw hw
      exact (ew hw.1).trans (tw hw))
    have zd : z ∈ D := ⟨hz,mem_chart_source _ _⟩
    exact da.differentiableAt ((u.isOpenMap D op).mem_nhds (mem_image_of_mem u zd))
  let g := p.f
  let U := p.U
  have cm := deformed_analytic μ
  let := deformedAtlas μ
  let : IsManifold 𝓘(ℂ) ω X := cm
  change MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (u '' U)
  rintro _ ⟨z,hz,rfl⟩
  apply MDifferentiableAt.mdifferentiableWithinAt
  have target : f (u z) ∈ (chartAt ℂ (g z)).source := by
    rw [show f (u z) = g z from congrArg g (u.symm_apply_apply z)]
    exact mem_chart_source _ _
  exact (inCharts (f := f) (p := u z) (q := g z) (mem_chart_source _ _) target).mpr (coord z hz)

end Quasiconformal.Tensor
end
