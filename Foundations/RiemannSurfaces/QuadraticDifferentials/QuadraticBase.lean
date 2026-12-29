/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public import Foundations.RiemannSurfaces.SphereMarking
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Lagrange
public import Foundations.SurfaceTopology.Orientation
public import Foundations.RiemannSurfaces.ComplexInverse
public import TeichmullerSpace.Reduction
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section
/-! # Affine coordinates for Beltrami and quadratic differentials on the sphere

The coefficient pullback and the test pairing are defined before
choosing a complex atlas on the space of marked surfaces. -/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Thurston.Sphere OnePoint Manifold

namespace Surface
noncomputable section

namespace SphereQuadratic

/-- For a finite marked set P use the numerator of
    p(z) dz² / ∏_{a ∈ P ∩ ℂ} (z - a).
The bound deg p < #P - 3 is the regularity condition at infinity, allowing
a simple pole there exactly when infinity is marked. -/
abbrev Q (P : Set Y) := ↥(Polynomial.degreeLT ℂ (P.ncard - 3))

def finiteMarks (P : Set Y) : Set ℂ := {z | (z : Y) ∈ P}

variable {P P' : Set Y}

/-- The coefficient can be assigned arbitrary values on the finite set of
marks for integration and for identities of meromorphic differentials. -/
def coeff (q : Q P) (z : ℂ) : ℂ :=
  q.val.eval z / ∏ᶠ a ∈ finiteMarks P, (z - a)

/-- Principal part in coordinate z at finite points, and 1/z at infinity.
Pairing with a tangent vector makes this independent of the local coordinate. -/
def principal (q : Q P) (x : Y) : ℂ := by
  classical
  exact if x ∈ P then
    match x with
    | (z : ℂ) => q.val.eval z / ∏ᶠ a ∈ (finiteMarks P \ {z}), (z - a)
    | ∞ => q.val.coeff (P.ncard - 4)
  else 0

/-- The principal parts are linear functions of the numerator. -/
def principalMap (P : Set Y) : Q P →ₗ[ℂ] (Y → ℂ) where
  toFun := principal
  map_add' q r := by
    ext x
    induction x using OnePoint.rec with
    | coe z =>
      by_cases h : (z : Y) ∈ P <;>
        simp [principal, h, Polynomial.eval_add, add_div]
    | infty =>
      by_cases h : (∞ : Y) ∈ P <;> simp [principal, h]
  map_smul' c q := by
    ext x
    induction x using OnePoint.rec with
    | coe z =>
      by_cases h : (z : Y) ∈ P <;>
        simp [principal, h, Polynomial.eval_smul, mul_div_assoc]
    | infty =>
      by_cases h : (∞ : Y) ∈ P <;> simp [principal, h]

def poles (q : Q P) : Set Y := {x | principal q x ≠ 0}

def area (q : Q P) : ℝ := ∫ z : ℂ, ‖coeff q z‖

/-- DH use twice the area for their cotangent norm. -/
def dhNorm (q : Q P) : ℝ := 2 * area q

/-- Coordinate values of infinitesimal Möbius transformations. -/
def mobiusField (a b c : ℂ) : Y → ℂ
  | (z : ℂ) => a * z ^ 2 + b * z + c
  | ∞ => -a

/-- The dual of infinitesimal point motions modulo infinitesimal
Möbius motions. Components outside P are zero by convention. -/
def moduliCotangent (P : Set Y) (hp : P.Finite) : Submodule ℂ (Y → ℂ) where
  carrier := {u | (∀ x ∉ P, u x = 0) ∧
    ∀ a b c : ℂ, (∑ x ∈ hp.toFinset, u x * mobiusField a b c x) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu, eu⟩ ⟨hv, ev⟩
    constructor
    · intro x hx
      simp [hu x hx, hv x hx]
    · intro a b c
      simp [add_mul, Finset.sum_add_distrib, eu, ev]
  smul_mem' := by
    rintro k u ⟨hu, eu⟩
    constructor
    · intro x hx
      simp [hu x hx]
    · intro a b c
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, eu, mul_zero]

/-- Scalar differential with the v3 finite and reciprocal charts. -/
def localDeriv (R : Y → Y) (x : Y) : ℂ :=
  deriv (fun z => chartAt ℂ (R x) (R ((chartAt ℂ x).symm z))) (chartAt ℂ x x)

def ramification (R : Y → Y) : Set Y := {x | localDeriv R x = 0}

/-- Identity at all but finitely many target points. This permits omitting
branch values, marked points, images of poles and the point at infinity. -/
def Push (R : Y → Y) (q : Q P') (r : Q P) : Prop :=
  ∀ᶠ w : ℂ in cofinite, coeff r w =
    ∑ᶠ x ∈ R ⁻¹' {(w : Y)}, coeff q (south x) / (localDeriv R x) ^ 2

/-- Degree away from the finite set of exceptional fibers. -/
def RationalDegree (R : Y → Y) (d : ℕ) : Prop :=
  RationalOnSphere R ∧ 0 < d ∧ ∀ᶠ w : Y in cofinite, (R ⁻¹' {w}).ncard = d

/-- A straight cylinder of height h and circumference c, embedded in the
marked sphere by a holomorphic map on its universal covering strip.
The two directions in the last field exclude multiple covers. -/
structure Cylinder (P : Set Y) where
  h : ℝ
  c : ℝ
  hpos : 0 < h
  cpos : 0 < c
  g : ℂ → Y
  hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (strip h)
  avoids : ∀ z ∈ strip h, g z ∉ P
  embedded : ∀ z ∈ strip h, ∀ w ∈ strip h,
    g z = g w ↔ ∃ k : ℤ, z = w + (k : ℂ) * (c : ℂ)

def Cylinder.region (A : Cylinder P) : Set Y := A.g '' strip A.h

def Cylinder.core (A : Cylinder P) : Set Y := Set.range (fun x : ℝ => A.g x)

def Cylinder.modulus (A : Cylinder P) : ℝ := A.h / A.c

/-- Ring definition of an orientation-preserving K-quasiconformal
self-homeomorphism. For each finite-modulus annulus its image admits
a cylindrical parametrization with modulus distorted by at most K. -/
def RingQC (K : ℝ) (h : Y ≃ₜ Y) : Prop :=
  1 ≤ K ∧ PositiveMarking h ∧
    ∀ A : Cylinder ∅, ∃ B : Cylinder ∅, B.region = h '' A.region ∧
      A.modulus / K ≤ B.modulus ∧ B.modulus ≤ K * A.modulus

def Cylinder.toFT (A : Cylinder P) : Surface.FiniteType.Cylinder P :=
  ⟨A.h,A.c,A.hpos,A.cpos,A.g,A.hol,A.avoids,A.embedded⟩

def Cylinder.ofFT (A : Surface.FiniteType.Cylinder P) : Cylinder P :=
  ⟨A.h,A.c,A.hpos,A.cpos,A.g,A.hol,A.avoids,A.embedded⟩

theorem RingQC.toFT {K : ℝ} {h : Y ≃ₜ Y} (qc : RingQC K h) : Surface.FiniteType.RingQC K h := by
  refine ⟨qc.1,fun A => ?_⟩
  obtain ⟨B,hB⟩ := qc.2.2 (Cylinder.ofFT A)
  exact ⟨B.toFT,hB⟩

theorem RingQC.ofFT {K : ℝ} {h : Y ≃ₜ Y} (qc : Surface.FiniteType.RingQC K h)
    (pos : PositiveMarking h) : RingQC K h := by
  refine ⟨qc.1,pos,fun A => ?_⟩
  obtain ⟨B,hB⟩ := qc.2 A.toFT
  exact ⟨Cylinder.ofFT B,hB⟩

/-- Bounded measurable affine representatives.
Changes at isolated exceptional points do not affect any integral. -/
def TestField (μ : ℂ → ℂ) : Prop :=
  (∃ B : ℝ, ∀ z, ‖μ z‖ ≤ B) ∧ Measurable μ

def beltramiPull (R : Y → Y) (μ : ℂ → ℂ) (z : ℂ) : ℂ :=
  μ (affine R z) * (starRingEnd ℂ) (localDeriv R ↑z) / localDeriv R ↑z

/-- Real testing with arbitrary scalar records both real and imaginary parts. -/
def test (q : Q P) (μ : ℂ → ℂ) (k : ℂ) : ℝ :=
  ∫ z : ℂ, (k * μ z * coeff q z).re

/-- An actual marking, before passage to the Teichmüller quotient. -/
structure Frame (S : Type) [TopologicalSpace S] [ChartedSpace Plane S] where
  a : S ≃ₜ Y
  pos : PositiveMarking a

end SphereQuadratic

namespace SphereQuadratic
theorem localDeriv_analytic {R : Y → Y} (hR : RationalOnSphere R) (z : ℂ) (hz : R (z : Y) ≠ ∞) :
    AnalyticAt ℂ (fun w : ℂ => localDeriv R ↑w) z := by
  apply (affine_analytic hR.mdifferentiable z hz).deriv.congr
  have hc := hR.1.comp (OnePoint.continuous_coe (X := ℂ))
  filter_upwards [hc.continuousAt.eventually_ne hz] with t ht
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (show R (t : Y) ≠ ∞ from ht)
  change deriv (affine R) t = localDeriv R ↑t
  rw [localDeriv, chart_coe, south_coe, ← hw, chart_coe]
  rfl

end SphereQuadratic

namespace SphereQuadratic.AreaFormula
open TopologicalSpace
variable {R : Y → Y} {d : ℕ} {P P' : Set Y}

theorem ae_of_cofinite {p : ℂ → Prop} (h : ∀ᶠ z in cofinite, p z) :
    ∀ᵐ z : ℂ, p z :=
  ae_iff.mpr ((eventually_cofinite.mp h).measure_zero volume)

theorem der (hR : RationalOnSphere R) (z : ℂ) (hz : R z ≠ ∞) :
    HasStrictDerivAt (affine R) (localDeriv R z) z := by
  obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp hz
  rw [localDeriv,chart_coe,south_coe,← hw,chart_coe]
  exact (affine_analytic hR.mdifferentiable z hz).hasStrictDerivAt

def jac (R : Y → Y) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (localDeriv R z)).restrictScalars ℝ

end SphereQuadratic.AreaFormula

namespace Ramification
open Polynomial

def wr (p q : ℂ[X]) := derivative p * q - p * derivative q

end Ramification
end
end Surface
