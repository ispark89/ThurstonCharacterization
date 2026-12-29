/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.SurfaceBeltrami
public import Foundations.Quasiconformal.Beltrami.Wirtinger
public import Foundations.TeichmullerSpaces.Distortion

@[expose] public section
open Surface Surface.FiniteType
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Tensor

variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- Quasiconformality together with the Beltrami equation on every local
parameter, tested in every preferred chart of the target. -/
def Solves (μ : Ball X) (u : X ≃ₜ Z) : Prop :=
  (∃ K, RingQC K u) ∧
  ∀ (p : Param X) (y : Z),
    let d := chartAt ℂ y
    let w := d ∘ u ∘ p.f
    ∀ᵐ z : ℂ ∂volume, z ∈ p.U → u (p.f z) ∈ d.source →
      DifferentiableAt ℝ w z ∧
      Surface.Beltrami.dbar (fderiv ℝ w z) =
        μ.val p z * Surface.Beltrami.dz (fderiv ℝ w z)

end Quasiconformal.Tensor
end
