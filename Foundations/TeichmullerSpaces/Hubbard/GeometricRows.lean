/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.RowLengths

@[expose] public section
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Complex Function
open Surface.Weyl RiemannSurface.Flat Quasiconformal.Rings
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Hubbard

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  {P : Set X} {q : QuadraticDifferential P} {K L : ℝ} {g h : X ≃ₜ Z} {pos : 0 < K}
  {J : Set X} {W : Type} [MetricSpace W]

/-- Remaining geometric data in the punctured target. The two maps use
the same metric model, and the track bound is independent of the boxes. -/
structure RowGeometry (C : StretchAtlas q h pos) (g : X ≃ₜ Z) where
  space : Type
  [metric : MetricSpace space]
  e : Z → space
  chart : ChartDistances C e
  F : C(↥(Pᶜ),space)
  G : C(↥(Pᶜ),space)
  refMap : ∀ x : ↥(Pᶜ), F x = e (h x)
  compMap : ∀ x : ↥(Pᶜ), G x = e (g x)
  shortest : ShortestRows q F
  hom : F.Homotopy G
  δ : ℝ
  nonneg : 0 ≤ δ
  move : ∀ x, (hom.evalAt x).length ≤ ENNReal.ofReal δ

attribute [instance] RowGeometry.metric
variable [ConnectedSpace X] [SecondCountableTopology Z] [CompactSpace X] [CompactSpace Z]
  [MeasurableSpace X] [BorelSpace X]
  {C : StretchAtlas (opposite q) h pos} {H : X → ℝ}

/-- Hubbard's two length bounds before integration over the transverse
interval. The competitor's speed estimate follows from ring QC. -/
theorem HorizontalSpeed.box_bound (speed : HorizontalSpeed C g H)
    (b : S ≃ₜ X) (bs : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    (a : (opposite q).area univ = 1) (M : RowGeometry C g)
    (R : ReturnBox (opposite q) J) (inj : InjOn R.f (flowBox R.T R.H)) :
    (R.toStrip C inj).LineBound H M.δ := by
  change ∀ᵐ y ∂volume.restrict (Ioo 0 R.H),
    IntegrableOn (fun x => H ((R.toStrip C inj).coord (x,y))) (Ioo 0 R.T) →
    (if R.cylinder then R.T else R.T - 2*M.δ) ≤
      ∫ x in Ioo 0 R.T, H ((R.toStrip C inj).coord (x,y))
  filter_upwards [speed.row_length b bs orient qc a M.chart M.compMap R inj,
    ae_restrict_mem measurableSet_Ioo] with y upper hy int
  have yb : y ∈ R.base := by rwa [R.interval]
  have eq : (fun x => H ((R.toStrip C inj).coord (x,y))) =ᵐ[volume.restrict (Ioo 0 R.T)]
      (fun x => H (R.f (xy x y))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change H (R.placement (measurableEquivRealProd.symm (x,y))) = _
    rw [xy_coords,R.placed (R.domain _ yb _ (Ioo_subset_Icc_self hx))]
  obtain ⟨nonneg,le⟩ := upper yb ((integrable_congr eq).mp int)
  rw [integral_congr_ae eq]
  obtain ⟨seg,loop⟩ := M.shortest J R inj y yb
  cases hc : R.cylinder with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    exact rectangle_length M.hom (R.rowPath y yb) M.nonneg M.move (seg hc) nonneg le
  | true =>
    simp only [↓reduceIte]
    exact cylinder_length M.hom ((R.rowPath y yb).cast rfl (R.row_loop hc y yb))
      (loop hc) nonneg le

theorem HorizontalSpeed.long_estimates [SecondCountableTopology X]
    (speed : HorizontalSpeed C g H)
    (b : S ≃ₜ X) (bs : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g)) (qc : RingQC L g)
    (a : (opposite q).area univ = 1) (M : RowGeometry C g) :
    LongRectangles C.sourceArea H M.δ :=
  long_rectangles_of_boxes C a fun _ R j => speed.box_bound b bs orient qc a M R j

end Teichmuller.Hubbard
