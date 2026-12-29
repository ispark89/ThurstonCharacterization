/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.SurfaceComparison
public import Foundations.TeichmullerSpaces.Hubbard.GeometricRows
public import Foundations.TeichmullerSpaces.Hubbard.ScaledPieces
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

/-- The metric and geodesic problem is isolated from the decomposition,
the Sobolev estimates and the equality case. The geometric premise does
not refer to horizontal derivatives, integrals or families of long boxes. -/
theorem uniqueness_of_row_geometry (fin : P.Finite)
    (tm : TeichmullerMap M N K h) (qc : RingQC L g)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    (geom : ∀ (gt : 1 < K) (q : QuadraticDifferential (M.f '' P)) (μ : Ball M.X),
      q.area univ = 1 → TensorOf q ((K-1)/(K+1)) μ → Solves μ h →
      ∀ C : StretchAtlas (opposite q) h (zero_lt_one.trans gt), Nonempty (RowGeometry C g)) :
    K ≤ L ∧ (L = K →
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h.symm.trans g) ∧
       MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g.symm.trans h)) ∧ (Negative S P → g = h)) := by
  refine uniqueness_of_horizontal_estimates M N fin tm qc iso ?_
  intro gt q μ a dir sol C H speed
  let : MeasurableSpace M.X := borel M.X
  let : BorelSpace M.X := ⟨rfl⟩
  let : CompactSpace M.X := M.f.compactSpace
  let : CompactSpace N.X := N.f.compactSpace
  have og : IsOrientationPreservingMarking (M.f.trans g) :=
    orientation_of_isotopic iso N.orientation
  obtain ⟨D⟩ := geom gt q μ a dir sol C
  exact ⟨D.δ,speed.long_estimates M.f M.orientation og qc ((opposite_area q univ).trans a) D⟩

/-- Separate the dilatation inequality from conformal rigidity. -/
theorem extremality_of_row_geometry (fin : P.Finite)
    (tm : TeichmullerMap M N K h) (qc : RingQC L g)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    (geom : ∀ (gt : 1 < K) (q : QuadraticDifferential (M.f '' P)) (μ : Ball M.X),
      q.area univ = 1 → TensorOf q ((K-1)/(K+1)) μ → Solves μ h →
      ∀ C : StretchAtlas (opposite q) h (zero_lt_one.trans gt), Nonempty (RowGeometry C g)) :
    K ≤ L := by
  by_cases gt : 1 < K
  case neg => exact (le_of_not_gt gt).trans qc.1
  let : MeasurableSpace M.X := borel M.X
  let : MeasurableSpace N.X := borel N.X
  let : BorelSpace M.X := ⟨rfl⟩
  let : BorelSpace N.X := ⟨rfl⟩
  let : CompactSpace M.X := M.f.compactSpace
  let : CompactSpace N.X := N.f.compactSpace
  have og : IsOrientationPreservingMarking (M.f.trans g) :=
    orientation_of_isotopic iso N.orientation
  obtain ⟨q,μ,C,H,J,a,dir,sol,prob,_,mh,_,sp,area,est,_⟩ := surface_area_formula M N fin tm gt qc iso
  obtain ⟨D⟩ := geom gt q μ a dir sol C
  have rect := sp.long_estimates M.f M.orientation og qc ((opposite_area q univ).trans a) D
  have hi := integrable_horizontal_of_distortion (n := H) (zero_lt_one.trans gt) area mh.aemeasurable
    (est.mono (fun _ e => ⟨e.1,le_rfl⟩)) (est.mono (fun _ e => e.2))
  exact (extremality (n := H) (zero_lt_one.trans gt) area
    (est.mono (fun _ e => ⟨e.1,le_rfl⟩)) (est.mono (fun _ e => e.2))
    (rect.arbitrarilyFine hi)).1

section Estimate
variable {X Z S₀ : Type} [TopologicalSpace S₀] [ChartedSpace Plane S₀]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  [ConnectedSpace X] [SecondCountableTopology Z] [CompactSpace X] [CompactSpace Z]
  [MeasurableSpace X] [BorelSpace X]
  {P₀ J : Set X} {q : QuadraticDifferential P₀} {g₀ h₀ : X ≃ₜ Z} {pos : 0 < K}
  {C : StretchAtlas (opposite q) h₀ pos} {H : X → ℝ}

/-- Lemma 5.3.9 under the metric hypotheses. On a cut cylinder
the coefficient is exactly one and no length threshold is imposed. -/
theorem lemma_5_3_9_of_row_geometry (speed : HorizontalSpeed C g₀ H)
    (b : S₀ ≃ₜ X) (bs : IsOrientationPreservingMarking b)
    (orient : IsOrientationPreservingMarking (b.trans g₀)) (qc : RingQC L g₀)
    (a : (opposite q).area univ = 1) (D : RowGeometry C g₀)
    (R : ReturnBox (opposite q) J) (inj : InjOn R.f (flowBox R.T R.H))
    (ih : Integrable H C.sourceArea) {ε : ℝ} (long : R.cylinder = false → 2*D.δ ≤ ε*R.T) :
    C.sourceArea.real R.region * (if R.cylinder then 1 else 1-ε) ≤
      ∫ x in R.region, H x ∂C.sourceArea := by
  let : IsFiniteMeasure C.sourceArea := C.source_finite
  exact (R.toStrip C inj).horizontal_estimate ih
    (speed.box_bound b bs orient qc a D R inj) long
end Estimate
end Teichmuller.Hubbard
