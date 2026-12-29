/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.MetricUniqueness

@[expose] public section
open Set Filter Topology Complex
noncomputable section
namespace Teichmuller.Hubbard

def TrackDisk (R : ℝ) (m : Bool) : Set ℂ := {z : ℂ | ‖z‖ < R ∧ (m = true → z ≠ 0)}

end Teichmuller.Hubbard
