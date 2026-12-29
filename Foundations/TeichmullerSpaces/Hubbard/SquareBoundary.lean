/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.MetricUniqueness
public import Foundations.RiemannSurfaces.Flat.ConeFan

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {p : X} {B L U : Set X}

/-- Away from the finitely many exceptional corners, each excision edge
bounds a coordinate half-plane. The chart is centered at the boundary point. -/
def SquareBoundary (q : QuadraticDifferential P) (Y F : Set X) (x : X) : Prop :=
  ∃ (D : Set ℂ) (f : ℂ → X) (σ τ : ℝ), IsOpen D ∧ NaturalDevelopment q D f ∧
    (0:ℂ) ∈ D ∧ f 0 = x ∧ (σ=1 ∨ σ= -1) ∧ (τ=1 ∨ τ= -1) ∧
    ((x ∈ F ∧ ∀ᶠ u in 𝓝 (0:ℂ), f u ∈ Y ↔ 0 ≤ σ*u.re ∨ 0 ≤ τ*u.im) ∨
      (∀ᶠ u in 𝓝 (0:ℂ), f u ∈ Y ↔ 0 ≤ σ*u.re) ∨
      (∀ᶠ u in 𝓝 (0:ℂ), f u ∈ Y ↔ 0 ≤ τ*u.im))

end Teichmuller.Hubbard
