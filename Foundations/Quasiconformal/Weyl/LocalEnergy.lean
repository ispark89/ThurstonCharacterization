/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.Difference

@[expose] public section
/-! # Uniform difference energy on compact subsets -/
open MeasureTheory Topology Filter
noncomputable section
namespace Surface.Weyl

def LocalEnergy (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ (s : Set ℂ), IsCompact s → s ⊆ D → ∀ a : ℂ, ‖a‖ = 1 →
    ∃ C : ℝ, ∀ᶠ n in atTop, (∫ z in s, ‖diff f a n z‖ ^ 2) ≤ C

end Surface.Weyl
end
