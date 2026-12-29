/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GlobalPieces

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  [MeasurableSpace X] [BorelSpace X]

namespace ReturnBox
variable (R : ReturnBox q J) (C : StretchAtlas q h pos)

/-- The pushforward of restricted Lebesgue area by a single embedded box. -/
theorem measure_preserving (inj : InjOn R.f (flowBox R.T R.H)) :
    MeasurePreserving R.placement (volume.restrict (flowBox R.T R.H))
      (C.sourceArea.restrict R.region) := by
  classical
  let U := flowBox R.T R.H
  have m : Measurable R.placement :=
    R.nat.hol.continuousOn.measurable_piecewise continuousOn_const R.op.measurableSet
  have eq : EqOn R.placement R.f U := fun _ hz => R.placed (R.domain_sub hz)
  refine ⟨m,Measure.ext (fun s hs => ?_)⟩
  change ((volume.restrict U).map R.placement) s = (C.sourceArea.restrict (R.f '' U)) s
  rw [Measure.map_apply m hs,Measure.restrict_apply (hs.preimage m),
    Measure.restrict_apply hs,← eq.image_eq,← image_preimage_inter,
    (eq.mono (inter_subset_right (s := R.placement ⁻¹' s))).image_eq]
  exact (C.source_natural (flowBox_open _ _) (R.nat.mono R.domain_sub) inj inter_subset_right
    ((hs.preimage m).inter (flowBox_open _ _).measurableSet)).symm

/-- Boxes from different components may have different first-return sections. -/
def toStrip (inj : InjOn R.f (flowBox R.T R.H)) : StripChart C.sourceArea where
  piece := R.region
  length := R.T
  height := R.H
  length_pos := R.length
  height_pos := R.height
  cylinder := R.cylinder
  coord := R.placement ∘ measurableEquivRealProd.symm
  inj := by
    intro u hu v hv e
    have ju : measurableEquivRealProd.symm u ∈ flowBox R.T R.H := hu
    have jv : measurableEquivRealProd.symm v ∈ flowBox R.T R.H := hv
    apply measurableEquivRealProd.symm.injective
    apply inj ju jv
    rwa [Function.comp_apply,Function.comp_apply,
      R.placed (R.domain_sub ju),R.placed (R.domain_sub jv)] at e
  seam := by
    intro hc y hy
    have yb : y ∈ R.base := by rw [R.interval]; exact hy
    simp only [Function.comp_apply,xy_coords]
    rw [R.placed (R.domain _ yb _ ⟨le_rfl,R.length.le⟩),
      R.placed (R.domain _ yb _ ⟨R.length.le,le_rfl⟩)]
    exact R.seam hc y yb
  mp := by
    rw [Measure.prod_restrict]
    exact (R.measure_preserving C inj).comp
      ((volume_preserving_equiv_real_prod.symm measurableEquivRealProd).restrict_preimage
        (flowBox_open R.T R.H).measurableSet)

end ReturnBox
end Teichmuller.Hubbard
