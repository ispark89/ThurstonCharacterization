/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section
/-! # Directional differences and energy in the plane -/
open MeasureTheory Topology Filter
noncomputable section
namespace Surface.Weyl

def step (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

def diff (u : ℂ → ℂ) (a : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (step n : ℂ)⁻¹ * (u (z + step n • a) - u z)

def Energy (u : ℂ → ℂ) : Prop :=
  ∀ a : ℂ, ‖a‖ = 1 → ∃ C : ℝ, ∀ᶠ n in atTop,
    MemLp (diff u a n) 2 (volume : Measure ℂ) ∧
    (∫ z : ℂ, ‖diff u a n z‖ ^ 2) ≤ C

end Surface.Weyl
end
