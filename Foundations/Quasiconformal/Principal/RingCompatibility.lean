/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.PrincipalModulus
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

open Surface Surface.FiniteType

/-- Compatibility only. The old analytic-to-ring theorem invokes MRMT for
cylinder existence. Do not use this corollary in the construction of MRMT. -/
theorem principalPlane_ring_via_existing_MRMT {μ : Coeff} {m : ℂ → ℂ}
    (dm : ContDiff ℝ 2 m) (cm : HasCompactSupport m) (rep : ⇑μ =ᵐ[volume] m)
    (small : ‖μ‖ < 1) (R : ℝ) (supp : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → μ z = 0) :
    ∃ g : ℂ ≃ₜ ℂ, ⇑g = principalPlane (localizedDensity beurlingL2 R μ) ∧
      IsLeast {J : ℝ | RingQC J g} ((1+‖μ‖)/(1-‖μ‖)) := by
  obtain ⟨g,e,a,_,iff⟩ := principalPlane_modulus dm cm rep small R supp
  refine ⟨g,e,iff.mp fun A => ?_⟩
  obtain ⟨B,h,_⟩ := (Quasiconformal.analytic_qc_implies_geometric a).2 A
  exact ⟨B,h⟩
end Quasiconformal.AhlforsBers
end
