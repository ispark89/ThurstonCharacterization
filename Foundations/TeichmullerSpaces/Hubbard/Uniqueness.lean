/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.Comparison
public import Foundations.TeichmullerSpaces.Hubbard.LongRectangles
public import Foundations.TeichmullerSpaces.Hubbard.NaturalStretch

@[expose] public section
/-! # Theorem 5.3.12 from the geometric length and area estimates

The two remaining inputs in the nonconformal case are explicitly visible.
No Teichmüller theorem is imported here, including for the equality case.
-/
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory
open Quasiconformal.Tensor
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Hubbard

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {K L : ℝ}

/-- The conclusion for a prescribed initial differential and a given
competitor. The line estimate is needed only on almost all horizontals. -/
theorem uniqueness_of_long_rectangles [CompactSpace S] (fin : P.Finite)
    (M N : MarkedRiemannSurface S P) {h : M.X ≃ₜ N.X}
    (ih : SurfaceIsotopicRel (M.f.trans h).toContinuousMap N.f.toContinuousMap P)
    {q : QuadraticDifferential (M.f '' P)} {μ : Ball M.X}
    (hp : 0 < K) (dir : TensorOf q ((K-1)/(K+1)) μ) (sol : Solves μ h)
    (g : M.X ≃ₜ N.X) (qc : RingQC L g)
    (ig : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    [MeasurableSpace M.X] {m : Measure M.X} [IsProbabilityMeasure m]
    {H J : M.X → ℝ} {δ : ℝ} (flat : FlatIntegrals q g K m H J)
    (mh : AEMeasurable H m) (rect : LongRectangles m H δ) :
    K ≤ L ∧ (L = K →
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h.symm.trans g) ∧
       MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g.symm.trans h)) ∧ (Negative S P → g = h)) := by
  have ornt : IsOrientationPreservingMarking (M.f.trans g) :=
    orientation_of_isotopic ig N.orientation
  have est := (flat.sharp M.f M.orientation ornt qc hp dir).1
  have hi := integrable_horizontal_of_distortion (n := H) hp flat.area mh
    (est.mono (fun _ e => ⟨e.1,le_rfl⟩)) (est.mono (fun _ e => e.2))
  obtain ⟨le,eq⟩ := flat.comparison M.f M.orientation ornt qc hp dir (rect.arbitrarilyFine hi)
  exact ⟨le,fun lk => equality_of_preferred_tensor fin M N ih ig sol qc
    (Eventually.of_forall (eq lk))⟩

/-- The original conclusion, with the geometric obligations isolated
only in the stretch branch. In particular no geometric estimates or
choice of a differential are required for K = 1. -/
theorem uniqueness_of_geometry [CompactSpace S] (fin : P.Finite)
    (M N : MarkedRiemannSurface S P) {h : M.X ≃ₜ N.X}
    (teich : TeichmullerMap M N K h) (g : M.X ≃ₜ N.X)
    (qc : RingQC L g)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    (geom : 1 < K → ∀ (q : QuadraticDifferential (M.f '' P)) (μ : Ball M.X),
      q.area univ = 1 → TensorOf q ((K-1)/(K+1)) μ → Solves μ h →
      letI : MeasurableSpace M.X := borel M.X
      ∃ (m : Measure M.X) (H J : M.X → ℝ) (δ : ℝ), IsProbabilityMeasure m ∧
        FlatIntegrals q g K m H J ∧ AEMeasurable H m ∧ LongRectangles m H δ) :
    K ≤ L ∧ (L = K →
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h.symm.trans g) ∧
       MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g.symm.trans h)) ∧ (Negative S P → g = h)) := by
  by_cases k1 : K = 1
  · subst K
    exact teichmuller_uniqueness_one fin M N teich g qc iso
  obtain ⟨_,ih,_,_,e⟩ := teich
  obtain ⟨k,q,μ,a,dir,sol⟩ := e.resolve_left (fun eq => k1 eq.1)
  let : MeasurableSpace M.X := borel M.X
  obtain ⟨m,H,J,δ,prob,flat,mh,rect⟩ := geom k q μ a dir sol
  exact uniqueness_of_long_rectangles fin M N ih (zero_lt_one.trans k) dir sol g qc iso flat mh rect

end Teichmuller.Hubbard
