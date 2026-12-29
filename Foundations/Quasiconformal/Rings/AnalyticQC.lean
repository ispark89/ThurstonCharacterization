/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.Branched

@[expose] public section
open Surface Thurston Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff
noncomputable section
namespace Surface

/-- Forward direction of the classical sharp analytic characterization:
ring quasiconformality implies the analytic condition in holomorphic
parameters, including at branch points. -/
theorem _root_.Quasiconformal.geometric_qc_implies_analytic {X Z : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    (K : ℝ) (g : X ≃ₜ Z) : Surface.FiniteType.RingQC K g → Surface.FiniteType.AnalyticQC K g :=
  fun h => Quasiconformal.Rings.Branch.branched h

/-- The original geometric Stoïlow statement, using the proved forward
direction of analytic characterization and the proved straightening lemma. -/
theorem External.stoilow_factorization {X Z : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {K : ℝ} (g : X ≃ₜ Z) (qc : Surface.FiniteType.RingQC K g)
    {U : Set ℂ} (op : IsOpen U) (conn : IsPreconnected U)
    (f : ℂ → X) (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) :
    ∃ e : ℂ ≃ₜ ℂ, Surface.FiniteType.RingQC K e ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ f ∘ e.symm) (e '' U) :=
  Weyl.analytic_stoilow_factorization g (Quasiconformal.geometric_qc_implies_analytic K g qc)
    op conn f hol

end Surface
end
