/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.MidTransport
public import Foundations.TeichmullerSpaces.Hubbard.WedgeMid
public import Foundations.TeichmullerSpaces.Hubbard.SquareBoundary

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}

def MidRule (q : QuadraticDifferential P) (K : ℝ) {Y : Set X}
    (d : ↥Y → ↥Y → ℝ) (m : ↥Y → ↥Y → ↥Y) (x : ↥Y) : Prop :=
  ∀ {D : Set ℂ} {f : ℂ → X}, IsOpen D → NaturalDevelopment q D f →
    ∀ z ∈ D, f z = x.val → ∃ V ∈ 𝓝 z, ∀ u ∈ V, ∀ v ∈ V,
      ∀ a b : ↥Y, f u = a.val → f v = b.val →
      d a b = max |(u-v).re| (1/K*|(u-v).im|) ∧ (m a b).val = f ((u+v)/2)

end Teichmuller.Hubbard
