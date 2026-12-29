/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.BeltramiChain
public import Foundations.Quasiconformal.Beltrami.BeltramiCoeff
public import Foundations.Quasiconformal.Weyl.PlanarWeyl
public import Foundations.Quasiconformal.Tensor.BeltramiTests
public import Foundations.RiemannSurfaces.SphereMarking

@[expose] public section
/-! # Analytic inputs on Riemann surfaces and the change of coordinate formula

These inputs concern coefficient equations and motions of Riemann surfaces.
The pointwise a.e. equation is always used with ring quasiconformality.
In particular we never infer holomorphy from a bare a.e. differential.
-/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Thurston.Sphere OnePoint Manifold
noncomputable section
namespace Surface
open SphereQuadratic
namespace Beltrami

abbrev Disk := ↥(Metric.ball (0 : Coeff) 1)

def Solves (μ : Coeff) (h : Y ≃ₜ Y) : Prop :=
  (∃ K, RingQC K h) ∧ Equation μ h

def Normalized (h : Y ≃ₜ Y) : Prop :=
  h ((0 : ℂ) : Y) = ((0 : ℂ) : Y) ∧ h ((1 : ℂ) : Y) = ((1 : ℂ) : Y) ∧ h ∞ = ∞

/-- A coefficient family is holomorphic as an L∞-valued map on a neighborhood. -/
def Family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : E) (m : E → Disk) : Prop :=
  ∀ᶠ z in 𝓝 t, DifferentiableAt ℂ (fun x => (m x).val) z

end Beltrami
end Surface
end
