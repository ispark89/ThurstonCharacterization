/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.TrackedRows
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

/-- Uniformly short representatives of the tracks of a relative isotopy. -/
theorem tracked_comparison (fin : P.Finite) (tm : TeichmullerMap M N K h)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    {q : QuadraticDifferential (M.f '' P)} (a : q.area univ = 1) (D : FlatModel q K) :
    Nonempty (TrackedComparison D h g) := by
  let : CompactSpace M.X := M.f.compactSpace
  have loc := localTrackBound_of_disk _ _ (D.diskData (coefficient_nonzero_of_area a))
  obtain ⟨G,H,δ,rep,dp,move⟩ := isotopy_tracks M N fin tm iso D.restrict loc
  exact ⟨⟨G,H,rep,δ,dp,move⟩⟩

/-- Only the intrinsic length comparison for a fixed metric remains. -/
theorem uniqueness_of_minimizing_rows (fin : P.Finite)
    (tm : TeichmullerMap M N K h) (qc : RingQC L g)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    (short : ∀ (q : QuadraticDifferential (M.f '' P)) (a : q.area univ = 1)
      (gt : 1 < K), letI : CompactSpace M.X := M.f.compactSpace;
      MinimizingRows q (canonicalModel (coefficient_nonzero_of_area a)
        (zero_lt_one.trans gt)).restrict) :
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
  have ao := (opposite_area q univ).trans a
  let D := canonicalModel (coefficient_nonzero_of_area ao) (zero_lt_one.trans gt)
  obtain ⟨A⟩ := tracked_comparison M N fin tm iso ao D
  exact ⟨A.δ,long_rectangles_of_boxes C ao fun _ R inj =>
    speed.tracked_bound M.f M.orientation og qc ao A (short _ ao gt) R inj⟩

end Teichmuller.Hubbard
