/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.Horizontal
public import Foundations.TeichmullerSpaces.Hubbard.ReturnBoxes

@[expose] public section
/-! # Hubbard §5.3 on marked compactifications

The map, competitor, differential and atlas in the area integral are
the ones in the original problem. The long-return hypothesis is
separate from the integral argument. -/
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

/-- The normalized area identity and the full sharp pointwise inequality,
without any return map or length estimate. -/
theorem surface_area_formula (fin : P.Finite)
    (tm : TeichmullerMap M N K h) (gt : 1 < K)
    (qc : RingQC L g)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P) :
    letI : MeasurableSpace M.X := borel M.X
    letI : MeasurableSpace N.X := borel N.X
    ∃ (q : QuadraticDifferential (M.f '' P)) (μ : Ball M.X)
      (C : StretchAtlas (opposite q) h (zero_lt_one.trans gt)) (H J : M.X → ℝ),
      q.area univ = 1 ∧ TensorOf q ((K-1)/(K+1)) μ ∧ Solves μ h ∧
      IsProbabilityMeasure C.sourceArea ∧ C.targetArea.real univ = 1/K ∧
      Measurable H ∧ Measurable J ∧ HorizontalSpeed C g H ∧
      (∫ t, J t ∂C.sourceArea) = 1/K ∧
      (∀ᵐ t ∂C.sourceArea, 0 ≤ H t ∧ H t ^ 2 ≤ L * J t) ∧
      FlatIntegrals q g K C.sourceArea H J := by
  let : MeasurableSpace M.X := borel M.X
  let : MeasurableSpace N.X := borel N.X
  let : BorelSpace M.X := ⟨rfl⟩
  let : BorelSpace N.X := ⟨rfl⟩
  let : CompactSpace M.X := M.f.compactSpace
  have og : IsOrientationPreservingMarking (M.f.trans g) :=
    orientation_of_isotopic iso N.orientation
  obtain ⟨_,q,μ,a,dir,sol⟩ := tm.2.2.2.2.resolve_left (fun h => gt.ne h.1.symm)
  obtain ⟨C⟩ := paired_atlas (pos := zero_lt_one.trans gt) a dir sol
  obtain ⟨H,J,mh,mj,sp,fc⟩ := comparison_fields C (fin.image M.f) a M.f M.orientation og qc
  have area := (opposite_area q univ).trans a
  exact ⟨q,μ,C,H,J,a,dir,sol,C.source_probability area,C.scaled_target_mass area,
    mh,mj,sp,fc.area,(fc.sharp M.f M.orientation og qc (zero_lt_one.trans gt) dir).1,fc⟩

/-- No area, measurability, distortion, or rigidity assumptions are needed
here. The remaining input is the horizontal length estimate on long
rectangles and cylinders for the intrinsic horizontal speed. -/
theorem uniqueness_of_horizontal_estimates (fin : P.Finite)
    (tm : TeichmullerMap M N K h) (qc : RingQC L g)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    (lines : ∀ (gt : 1 < K) (q : QuadraticDifferential (M.f '' P)) (μ : Ball M.X),
      q.area univ = 1 → TensorOf q ((K-1)/(K+1)) μ → Solves μ h →
      ∀ (C : StretchAtlas (opposite q) h (zero_lt_one.trans gt)) (H : M.X → ℝ),
      HorizontalSpeed C g H →
      letI : MeasurableSpace M.X := borel M.X
      ∃ δ : ℝ, LongRectangles C.sourceArea H δ) :
    K ≤ L ∧ (L = K →
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h.symm.trans g) ∧
       MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g.symm.trans h)) ∧ (Negative S P → g = h)) := by
  by_cases gt : 1 < K
  · let : MeasurableSpace M.X := borel M.X
    let : MeasurableSpace N.X := borel N.X
    obtain ⟨q,μ,C,H,J,a,dir,sol,prob,_,mh,_,sp,_,_,fc⟩ := surface_area_formula M N fin tm gt qc iso
    obtain ⟨δ,rect⟩ := lines gt q μ a dir sol C H sp
    exact uniqueness_of_long_rectangles fin M N tm.2.1 (zero_lt_one.trans gt) dir sol g qc iso
      fc mh.aemeasurable rect
  · have one := le_antisymm (not_lt.mp gt) tm.2.2.1.1
    subst K
    exact teichmuller_uniqueness_one fin M N tm g qc iso

end Teichmuller.Hubbard
