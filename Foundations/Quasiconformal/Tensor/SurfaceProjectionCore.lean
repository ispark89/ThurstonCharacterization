/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.SurfaceBeltrami
public import Foundations.SurfaceTopology.FiniteType.SurfaceCover
public import Foundations.Quasiconformal.Tensor.QCTensor

@[expose] public section
open Surface Surface.FiniteType
/-! # Beltrami projection and conformal pullback with variable compactification

All equations are on complex charts of genuine Riemann surfaces.
A choice of solutions on each compactification is an explicit input.
No normalization by a triple of labels is imposed. Changing the choice
does not change the marked class. The proof uses factorization for
equal dilatations and the relative-isotopy theorem for finite covers.
-/
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Tensor

variable {X Y Z W : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  [TopologicalSpace W] [ChartedSpace ℂ W]

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Y] [IsManifold 𝓘(ℂ) ω Y]
  [T2Space Z] [IsManifold 𝓘(ℂ) ω Z] [T2Space W] [IsManifold 𝓘(ℂ) ω W]

/-- The square on arbitrary compactifications. The parameter
R ∘ (chartAt ℂ x).symm represents precisely the pulled-back tensor. -/
theorem holomorphic_square {u : Y ≃ₜ Z} {v : X ≃ₜ W} {R : X → Y}
    (r : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R) (fin : ∀ y, (R ⁻¹' {y}).Finite)
    {μ : Ball Y} (hu : Solves μ u) (hv : Solves (pullBall r fin μ) v) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (u ∘ R ∘ v.symm) := by
  apply External.qc_weyl hu.1 hv.1 r fin
  apply Eventually.of_forall
  intro x
  let p := localParam x
  let q := post r fin p
  refine ⟨μ.val q, ?_, hu.2 q (u (R x)), hv.2 p (v x)⟩
  exact (Surface.Beltrami.ae_bound (μ.val q)).mono
    (fun _ h => h.trans_lt (local_norm μ q))

/-- Two normalized or unnormalized solutions of the same coefficient
determine conformally equivalent complex structures. -/
theorem transition {u : X ≃ₜ Z} {v : X ≃ₜ W} {μ : Ball X}
    (hu : Solves μ u) (hv : Solves μ v) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (v.symm.trans u) :=
  holomorphic_square (R := id) mdifferentiable_id (fun y => finite_singleton y) hu hv

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic

variable {S T : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
  [ConnectedSpace T] [ChartedSpace Plane T] [OrientedSurface T]

/-- Markings without punctures. We add the labels after solving the equation. -/
abbrev Base (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] :=
  MarkedRiemannSurface S ∅

/-- Analytic input on one unmarked compactification. The target complex
surface varies with μ. No continuity of the choices is required. -/
structure Integration (A : Base S) where
  deform : Ball A.X → Base S
  solves : ∀ μ, Solves μ (A.f.symm.trans (deform μ).f)

variable {A : Base T} {B : Base S}

def projection (I : Integration A) (P : Set T) (μ : Ball A.X) : TeichmullerSpace T P :=
  TeichmullerSpace.mk ((I.deform μ).remark P)

theorem projection_independent (I J : Integration A) (P : Set T) :
    projection I P = projection J P := by
  funext μ
  let g := A.f.symm.trans (I.deform μ).f
  let h := A.f.symm.trans (J.deform μ).f
  apply TeichmullerSpace.mk_eq_mk.mpr
  refine ⟨g.symm.trans h, transition (J.solves μ) (I.solves μ),
    transition (I.solves μ) (J.solves μ), ?_⟩
  change SurfaceIsotopicRel ((I.deform μ).f.trans (g.symm.trans h)).toContinuousMap
    (J.deform μ).f.toContinuousMap P
  have eq : (I.deform μ).f.trans (g.symm.trans h) = (J.deform μ).f := by
    ext1 x
    change (J.deform μ).f (A.f.symm (A.f ((I.deform μ).f.symm ((I.deform μ).f x)))) = _
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  rw [eq]
  exact ⟨ContinuousMap.HomotopyRel.refl _ _, fun _ => (J.deform μ).f.isHomeomorph⟩

end Quasiconformal.Tensor
end
