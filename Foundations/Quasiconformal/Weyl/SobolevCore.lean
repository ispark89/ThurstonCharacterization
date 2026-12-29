/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.SobolevStokes
public import Foundations.Quasiconformal.Weyl.AdmissibleEnergy

@[expose] public section
open Set Filter MeasureTheory Complex Topology
noncomputable section
namespace Surface.Weyl
open Beltrami

variable {D : Set ℂ} {f X Y : ℂ → ℂ}

/-- Continuous weak solutions of the Cauchy–Riemann equation are holomorphic.
The function need not be injective. -/
theorem Sobolev.holomorphic (op : IsOpen D) (hf : Sobolev D f X Y) (cf : ContinuousOn f D)
    (eq : ∀ᵐ z, z ∈ D → X z + I * Y z = 0) : DifferentiableOn ℂ f D := by
  have t := hf.factor op cf (g := id) (Admissible.smooth op contDiff_id)
    (injOn_id _) (fun ou _ => by simpa using ou) (w := f) (fun _ _ => rfl)
    (μ := fun _ => 0) (by
      filter_upwards [eq] with z e hz
      simp [e hz,dbar])
  exact fun z hz => (t z hz).differentiableWithinAt

/-- Local Sobolev regularity with a specified bound on the weak dilatation. -/
def WeakBound (k : ℝ) (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ X Y : ℂ → ℂ, Sobolev D f X Y ∧ ∀ᵐ z, z ∈ D →
    ‖(X z + I * Y z)/2‖ ≤ k * ‖(X z - I * Y z)/2‖

end Surface.Weyl
end
