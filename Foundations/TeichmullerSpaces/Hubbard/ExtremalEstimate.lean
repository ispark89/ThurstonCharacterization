/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ShortestHorizontals
@[expose] public section

open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory
open Quasiconformal.Tensor RiemannSurface.Flat
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Hubbard

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic
  MarkedRiemannSurface.connected MarkedRiemannSurface.secondCountable

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {K L : ℝ} (M N : MarkedRiemannSurface S P)
  {h g : M.X ≃ₜ N.X}

/-- Hubbard I, Lemma 5.3.9. One constant works for all boxes. On a
cylinder there is no loss and no lower bound on the circumference. -/
theorem lemma_5_3_9 (fin : P.Finite) (tm : TeichmullerMap M N K h)
    (qc : RingQC L g)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    {q : QuadraticDifferential (M.f '' P)} (a : q.area univ = 1) {kp : 0 < K}
    {C : StretchAtlas (opposite q) h kp} {H : M.X → ℝ} (sp : HorizontalSpeed C g H) :
    letI : MeasurableSpace M.X := borel M.X
    ∃ δ : ℝ, 0 ≤ δ ∧ LongRectangles C.sourceArea H δ ∧
      ∀ (J : Set M.X) (R : ReturnBox (opposite q) J), InjOn R.f (flowBox R.T R.H) →
        Integrable H C.sourceArea → ∀ ε : ℝ, (R.cylinder = false → 2*δ ≤ ε*R.T) →
        C.sourceArea.real R.region * (if R.cylinder then 1 else 1-ε) ≤
          ∫ x in R.region, H x ∂C.sourceArea := by
  let : MeasurableSpace M.X := borel M.X
  let : BorelSpace M.X := ⟨rfl⟩
  let : CompactSpace M.X := M.f.compactSpace
  let : CompactSpace N.X := N.f.compactSpace
  have og := orientation_of_isotopic iso N.orientation
  have ao := (opposite_area q univ).trans a
  have nz := coefficient_nonzero_of_area ao
  obtain ⟨A⟩ := tracked_comparison M N fin tm iso ao (canonicalModel nz kp)
  have lines (J : Set M.X) (R : ReturnBox (opposite q) J) (j : InjOn R.f (flowBox R.T R.H)) :=
    sp.tracked_bound M.f M.orientation og qc ao A (minimizing_rows nz kp) R j
  refine ⟨A.δ,A.nonneg,long_rectangles_of_boxes C ao lines,?_⟩
  intro J R j ih ε long
  let : IsFiniteMeasure C.sourceArea := C.source_finite
  exact (R.toStrip C j).horizontal_estimate ih (lines J R j) long

/-- Extremality alone uses no uniformization or existence axiom. -/
theorem teichmuller_extremality (fin : P.Finite)
    (tm : TeichmullerMap M N K h) (qc : RingQC L g)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P) :
    K ≤ L := by
  by_cases gt : 1 < K
  case neg => exact (le_of_not_gt gt).trans qc.1
  let : MeasurableSpace M.X := borel M.X
  let : MeasurableSpace N.X := borel N.X
  obtain ⟨q,μ,C,H,J,a,_,_,prob,_,mh,_,sp,area,est,_⟩ := surface_area_formula M N fin tm gt qc iso
  obtain ⟨_,_,rect,_⟩ := lemma_5_3_9 M N fin tm qc iso a sp
  have hi := integrable_horizontal_of_distortion (n := H) (zero_lt_one.trans gt) area mh.aemeasurable
    (est.mono (fun _ e => ⟨e.1,le_rfl⟩)) (est.mono (fun _ e => e.2))
  exact (extremality (n := H) (zero_lt_one.trans gt) area
    (est.mono (fun _ e => ⟨e.1,le_rfl⟩)) (est.mono (fun _ e => e.2))
    (rect.arbitrarilyFine hi)).1

end Teichmuller.Hubbard
