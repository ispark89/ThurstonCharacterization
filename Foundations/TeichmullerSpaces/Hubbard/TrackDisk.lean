module
public import Foundations.TeichmullerSpaces.Hubbard.MetricUniqueness

@[expose] public section
open Set Filter Topology Complex
noncomputable section
namespace Teichmuller.Hubbard

def TrackDisk (R : ℝ) (m : Bool) : Set ℂ := {z : ℂ | ‖z‖ < R ∧ (m = true → z ≠ 0)}

end Teichmuller.Hubbard
