/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.QuadraticBase
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
/-! # Quadratic differentials and horizontal cylinders on finite-type surfaces

The compactification is an arbitrary connected compact complex curve.
The marked set specifies the punctures and the allowed simple poles.
A differential in surface coordinates is a family of analytic coefficients
with the quadratic transition law. Its unsigned area is computed on disjoint
measurable chart pieces. The same statements also accept the concrete
polynomial presentation of differentials on the standard sphere.
-/
open Surface Thurston Thurston.Sphere Set MeasureTheory Filter Topology
open scoped Thurston.Sphere OnePoint Manifold ContDiff

namespace Surface
noncomputable section
namespace FiniteType
variable {X : Type} [TopologicalSpace X]

/-- Nonempty family of mutually disjoint, nonparallel essential curves. -/
structure CurveSystem (P : Set X) (n : ℕ) where
  nonempty : 0 < n
  curve : Fin n → Set X
  essential : ∀ i, Essential P (curve i)
  disjoint : ∀ i j, i ≠ j → Disjoint (curve i) (curve j)
  distinct : ∀ i j, i ≠ j → ¬ CurveIsotopic P (curve i) (curve j)

variable [ChartedSpace ℂ X]

abbrev Coordinate (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] :=
  ↥(atlas ℂ X)

/-- A section of the square of the holomorphic cotangent bundle on X ∖ P.
Coefficients are extended by zero on the deleted points and outside
coordinate images to make equality of sections unambiguous. -/
structure QuadraticDifferential (P : Set X) where
  coeff : Coordinate X → ℂ → ℂ
  zero_off : ∀ e z, z ∉ e.val.target ∨ e.val.symm z ∈ P → coeff e z = 0
  analytic : ∀ e z, z ∈ e.val.target → e.val.symm z ∉ P → AnalyticAt ℂ (coeff e) z
  overlap : ∀ e f x, x ∈ e.val.source → x ∈ f.val.source → x ∉ P →
    coeff e (e.val x) = coeff f (f.val x) * deriv (f.val ∘ e.val.symm) (e.val x) ^ 2
  simple : ∀ e a, a ∈ e.val.target → e.val.symm a ∈ P →
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u a ∧
      ∀ᶠ z in 𝓝[≠] a, (z - a) * coeff e z = u z
  integrable : ∀ e, IntegrableOn (fun z => ‖coeff e z‖) e.val.target

/-- Integrate |q| by packing disjoint pieces in finitely many charts.
A finite subcover of the compactification admits a measurable partition
subordinate to it. The square in the transition law is the real Jacobian
after taking the absolute value. -/
def QuadraticDifferential.area {P : Set X} (q : QuadraticDifferential P) (U : Set X) : ℝ :=
  sSup {a | ∃ (n : ℕ) (e : Fin n → Coordinate X) (s : Fin n → Set ℂ),
    (∀ i, MeasurableSet (s i) ∧ s i ⊆ (e i).val.target ∧ (e i).val.symm '' s i ⊆ U) ∧
    (∀ i j, i ≠ j → Disjoint ((e i).val.symm '' s i) ((e j).val.symm '' s j)) ∧
    a = ∑ i, ∫ z in s i, ‖q.coeff (e i) z‖}

/-- Pullback by the strip parametrization equals dz² on its domain. -/
def QuadraticDifferential.horizontal {P : Set X} (q : QuadraticDifferential P) (A : Cylinder P) : Prop :=
  ∀ z ∈ strip A.h, ∀ e : Coordinate X, A.g z ∈ e.val.source →
    q.coeff e (e.val (A.g z)) * deriv (e.val ∘ A.g) z ^ 2 = 1

/-- Charts work on every compact Riemann surface. Polynomial coordinates
are also available on the standard sphere for the rational-map proof. -/
inductive Presentation : (X : Type) → [TopologicalSpace X] → [ChartedSpace ℂ X] → Type 1
  | charts (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] : Presentation X
  | polynomial : Presentation Y

namespace Presentation

def Form : Presentation X → Set X → Type
  | @Presentation.charts X t c => QuadraticDifferential
  | .polynomial => SphereQuadratic.Q

def area : (M : Presentation X) → {P : Set X} → M.Form P → Set X → ℝ
  | @Presentation.charts X t c, _, q => QuadraticDifferential.area q
  | .polynomial, _, q => fun U => ∫ z : ℂ in {z : ℂ | (z : Y) ∈ U}, ‖SphereQuadratic.coeff q z‖

def horizontal : (M : Presentation X) → {P : Set X} → M.Form P → Cylinder P → Prop
  | @Presentation.charts X t c, _, q => QuadraticDifferential.horizontal q
  | .polynomial, _, q => fun A => ∀ z ∈ strip A.h, A.g z ≠ OnePoint.infty →
      SphereQuadratic.coeff q (south (A.g z)) * deriv (south ∘ A.g) z ^ 2 = 1

def Almost : Presentation X → (X → Prop) → Prop
  | @Presentation.charts X t c => fun p => ∀ e : Coordinate X, ∀ᵐ z : ℂ, z ∈ e.val.target → p (e.val.symm z)
  | .polynomial => fun p => ∀ᵐ z : ℂ, p z


variable (M : Presentation X) {P : Set X}

/-- Inclusion maximality among strip cylinders on which q pulls back to dz². -/
def Maximal (q : M.Form P) (A : Cylinder P) : Prop :=
  M.horizontal q A ∧ ∀ B : Cylinder P, M.horizontal q B →
    A.region ⊆ B.region → B.region ⊆ A.region

def ClosedLeaves (q : M.Form P) : Prop :=
  M.Almost (fun x => ∃ A : Cylinder P, M.Maximal q A ∧ x ∈ A.region)

/-- Unit area and the prescribed complete decomposition.
The family covers almost all of the surface in the conformal measure class. -/
def Strebel {n : ℕ} (Γ : CurveSystem P n) (v : Fin n → ℝ) (q : M.Form P) : Prop :=
  M.area q univ = 1 ∧
    ∃ (A : Fin n → Cylinder P) (s : ℝ), 0 < s ∧
      (∀ i, M.Maximal q (A i) ∧ CurveIsotopic P (A i).core (Γ.curve i) ∧
        (A i).modulus = s * v i) ∧
      (∀ i j, i ≠ j → Disjoint (A i).region (A j).region) ∧
      M.Almost (fun x => ∃ i, x ∈ (A i).region)

theorem almost_mono {p r : X → Prop} (h : M.Almost p) (inc : ∀ x, p x → r x) :
    M.Almost r := by
  cases M with
  | charts X => exact fun e => (h e).mono fun z hz hmem => inc _ (hz hmem)
  | polynomial => exact h.mono fun _ hx => inc _ hx

/-- The closed-leaf conclusion follows from the decomposition itself. -/
theorem closed_of_strebel {n : ℕ} {Γ : CurveSystem P n} {v : Fin n → ℝ}
    {q : M.Form P} (h : M.Strebel Γ v q) : M.ClosedLeaves q := by
  obtain ⟨_, A, _, _, info, _, full⟩ := h
  apply M.almost_mono full
  rintro x ⟨i, hi⟩
  exact ⟨A i, (info i).1, hi⟩

end Presentation

/-- Equality requires the second cylinder to be a straight subcylinder,
up to choice of scale, origin and simultaneous reversal of both axes. -/
def Cylinder.StraightIn {P : Set X} (B A : Cylinder P) : Prop :=
  ∃ (s : ℝ) (t : ℂ), 0 < |s| ∧ |s| * B.c = A.c ∧
    ∀ z ∈ strip B.h, (s : ℂ) * z + t ∈ strip A.h ∧
      B.g z = A.g ((s : ℂ) * z + t)

def flatRect {P : Set X} (B : Cylinder P) : Set ℂ :=
  {z | z ∈ strip B.h ∧ z.re ∈ Ioo 0 B.c}

end FiniteType
end
end Surface
