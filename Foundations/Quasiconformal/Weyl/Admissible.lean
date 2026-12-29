/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.LocalEnergy

@[expose] public section
open MeasureTheory
namespace Surface.Weyl

/-- Local continuity and almost-everywhere differentiability with uniform
local L² bounds on the directional difference quotients. -/
def Admissible (D : Set ℂ) (u : ℂ → ℂ) : Prop :=
  ContinuousOn u D ∧ (∀ᵐ z, z ∈ D → DifferentiableAt ℝ u z) ∧ LocalEnergy D u

end Surface.Weyl
