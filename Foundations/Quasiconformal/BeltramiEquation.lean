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
public import Foundations.TeichmullerSpaces.LineMotion
public import Foundations.Quasiconformal.MeasurableRiemannMapping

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

open Beltrami
open scoped ContDiff

namespace Beltrami

private theorem affine_local {f : Y → Y} {μ : ℂ → ℂ} (e : Equation μ f) {x : Y}
    (hx : x ≠ OnePoint.infty) (hf : f x ≠ OnePoint.infty) : Surface.FiniteType.LocalEq f x μ := by
  have c (p : Y) (hp : p ≠ OnePoint.infty) : chartAt ℂ p = south := by
    obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
    exact chart_coe z
  unfold Surface.FiniteType.LocalEq
  rw [c x hx, c (f x) hf]
  exact e.mono fun _ h _ _ => h

/-- Affine coefficients can omit the poles of both range coordinates. -/
theorem sphere_weyl {u v : Y ≃ₜ Y} {R : Y → Y} {μ : Disk}
    (qu : ∃ K, RingQC K u) (r : RationalOnSphere R)
    (fin : ∀ w, (R ⁻¹' {w}).Finite) (eq : Equation μ.val (u ∘ R))
    (sol : Solves μ.val v) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (u ∘ R ∘ v.symm) := by
  apply External.qc_weyl (qu.imp fun _ q => q.toFT)
    (sol.1.imp fun _ q => q.toFT) r.mdifferentiable fin
  filter_upwards [(finite_singleton (OnePoint.infty : Y)).eventually_cofinite_notMem,
    (fin (u.symm OnePoint.infty)).eventually_cofinite_notMem, (finite_singleton (v.symm OnePoint.infty)).eventually_cofinite_notMem]
      with x hx hu hv
  exact ⟨μ.val,(ae_bound μ.val).mono fun _ h => h.trans_lt (mem_ball_zero_iff.mp μ.property),
    affine_local eq hx (fun h => hu (u.eq_symm_apply.mpr h)),
    affine_local sol.2 hx (fun h => hv (v.eq_symm_apply.mpr h))⟩

section
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  (A : SphereMarking S)

def deform (μ : Disk) : SphereMarking S :=
  ⟨A.val.trans (solution μ).val,
    ((Positive.of_marking A.property).trans (Positive.of_marking (solution μ).property)).marking⟩

end

/-- Two QC coordinates solving the same equation differ by a conformal
change of range. The case R = id is all that is needed for comparison. -/
theorem transition {μ : Disk} {u v : Y ≃ₜ Y}
    (hu : Solves μ.val u) (hv : Solves μ.val v) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (v.symm.trans u) := by
  exact sphere_weyl (μ := μ) (R := id) hu.1
    (rationalOnSphere_of_mdifferentiable mdifferentiable_id (finite_singleton _))
    (fun y => finite_singleton y) hu.2 hv

theorem unique_solution {μ : Disk} {u : Y ≃ₜ Y}
    (hu : Solves μ.val u) (h : Normalized u) : u = (solution μ).val := by
  let v := (solution μ).val
  have pp := normalized μ
  have same (x : Y) (a : u x = x) (b : v x = x) : (v.symm.trans u) x = x := by
    rw [Homeomorph.trans_apply, show v.symm x = x from v.symm_apply_eq.mpr b.symm, a]
  have fi := fixes_three (transition (μ := μ) hu (solves μ))
    (OnePoint.coe_injective.ne (zero_ne_one : (0 : ℂ) ≠ 1))
    (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _)
    (same _ h.1 pp.1) (same _ h.2.1 pp.2.1) (same _ h.2.2 pp.2.2)
  ext1 x
  simpa only [v, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using fi (v x)

end Beltrami

namespace Beltrami

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {R : Y → Y} (r : RationalOnSphere R) (fin : ∀ w, (R ⁻¹' {w}).Finite)

def pullDisk (μ : Disk) : Disk := ⟨pull r fin μ.val, pull_ball r fin μ.property⟩

theorem pull_family {t : E} {m : E → Disk} (hm : Family t m) :
    Family t (pullDisk r fin ∘ m) :=
  hm.mono fun z hz => (pull r fin).differentiable.differentiableAt.comp z hz

/-- One fixed coefficient, no motion assumption. The a.e. chain rule
gives the equation required by quasiregular factorization. -/
theorem holomorphic_square {μ : Disk} {u : Y ≃ₜ Y} (hu : Solves μ.val u) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (u ∘ R ∘ (solution (pullDisk r fin μ)).val.symm) :=
  sphere_weyl (μ := pullDisk r fin μ) hu.1 r fin
    (equation_comp r fin (nonsingular r fin) hu.2 (pull_ae r fin μ.val))
    (solves _)

end Beltrami
end Surface
end
