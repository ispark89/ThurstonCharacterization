/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.PrincipalRigidity
@[expose] public section
/-! # Evaluation of the principal candidate -/
open MeasureTheory Set Filter Topology Complex Metric Bornology Surface Thurston Thurston.Sphere Polynomial
open scoped ENNReal OnePoint Thurston.Sphere Manifold
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Beltrami

variable {θ : ℝ} [Fact (1 ≤ ENNReal.ofReal (interpP θ))]

variable [Fact (1 ≤ ENNReal.ofReal (interpQ θ))]
  [ENNReal.HolderConjugate (ENNReal.ofReal (interpQ θ)) (ENNReal.ofReal (interpP θ))]

theorem principalCandidate_eq_principalPlane (hθ : θ ∈ Ioo (0:ℝ) 1) (R : ℝ) (μ : Coeff)
    (small : ‖μ‖ < 1) (contract : ‖μ‖ * ‖beurlingLp hθ‖ < 1) (w : ℂ) :
    principalCandidate (beurlingLp hθ) R w (interpQ_one_le hθ) (interpQ_lt_two hθ) μ =
      principalPlane (localizedDensity beurlingL2 R μ) w := by
  have hs := localizedDensity_support (beurlingLp hθ) R μ contract
  have he := localizedDensity_agrees_two hθ R μ contract small
  rw [principalCandidate,principalPlane,principalEval_apply,cauchyPotential]
  congr 2
  apply integral_congr_ae
  filter_upwards [hs,he] with z hz e
  by_cases hz' : z ∈ ball (0:ℂ) R
  · simp [diskKernel,hz',e,mul_comm]
  · simp [diskKernel,hz',hz hz',← e]

end Quasiconformal.AhlforsBers
end
