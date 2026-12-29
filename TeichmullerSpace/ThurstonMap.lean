/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Data.Set.Card
public import TeichmullerSpace.MarkedRiemannSurface

@[expose] public section

/-!
# Postcritically finite branched self-covers of the sphere

Local coordinates in the power-map model must be compatible with the chosen
orientation. They need not belong to the fixed atlas. The type of the sphere
is kept abstract, with a witness that it is homeomorphic to the Riemann sphere.
-/

open Surface Topology
open scoped OnePoint

namespace Thurston

variable {S : Type}

/-- Strict forward orbit of the critical set. A critical point itself occurs
only if it lies on a positive iterate of some critical point. -/
def postcritical (F : S → S) (e : S → ℕ) : Set S :=
  {y | ∃ x : S, 1 < e x ∧ ∃ n : ℕ, F^[n + 1] x = y}

theorem criticalValue_mem {F : S → S} {e : S → ℕ} {x : S} (hx : 1 < e x) :
    F x ∈ postcritical F e :=
  ⟨x, hx, 0, rfl⟩

theorem postcritical_forward (F : S → S) (e : S → ℕ) :
    Set.MapsTo F (postcritical F e) (postcritical F e) := by
  rintro _ ⟨x, hx, n, rfl⟩
  exact ⟨x, hx, n + 1, Function.iterate_succ_apply' F (n + 1) x⟩

variable [TopologicalSpace S] [ChartedSpace Plane S]

/-- An orientation-compatible topological coordinate into the complex plane. -/
def OrientedChart (c : OpenPartialHomeomorph S ℂ) : Prop :=
  let e : ℂ ≃ₜ Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  ∀ a ∈ atlas Plane S,
    IsOrientationPreserving (a.symm.trans (c.trans e.toOpenPartialHomeomorph))

/-- A positive local degree in the topological sense, including ordinary
points of local degree one. -/
def PowerModel (F : S → S) (x : S) (d : ℕ) : Prop :=
  0 < d ∧ ∃ c b : OpenPartialHomeomorph S ℂ,
    OrientedChart c ∧ OrientedChart b ∧
    x ∈ c.source ∧ F x ∈ b.source ∧ c x = 0 ∧ b (F x) = 0 ∧
    ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ F y ∈ b.source ∧ b (F y) = (c y) ^ d

/-- Data of a Thurston map. The degree on every fiber is counted with
multiplicity. The hypotheses record the finite covering data explicitly. -/
structure ThurstonMap (S : Type) [TopologicalSpace S] [ChartedSpace Plane S] where
  sphere : Nonempty (S ≃ₜ OnePoint ℂ)
  f : S → S
  continuous : Continuous f
  localDegree : S → ℕ
  model : ∀ x, PowerModel f x (localDegree x)
  degree : ℕ
  degree_ge_two : 2 ≤ degree
  fiber_finite : ∀ y, (f ⁻¹' {y}).Finite
  degree_formula : ∀ y, ∑ x ∈ (fiber_finite y).toFinset, localDegree x = degree
  pcf : (postcritical f localDegree).Finite

namespace ThurstonMap

variable (F : ThurstonMap S)

/-- The marked set is exactly the postcritical set. -/
def P : Set S := postcritical F.f F.localDegree

theorem mapsTo_P : Set.MapsTo F.f F.P F.P :=
  postcritical_forward F.f F.localDegree

theorem P_subset_preimage : F.P ⊆ F.f ⁻¹' F.P := F.mapsTo_P

theorem localDegree_one_off_preimage {x : S} (hx : F.f x ∉ F.P) :
    F.localDegree x = 1 := by
  have hp := (F.model x).1
  have hle : F.localDegree x ≤ 1 :=
    le_of_not_gt fun h => hx (criticalValue_mem h)
  exact le_antisymm hle hp

/-- Local degree of the nth iterate as a product along the orbit. -/
def iterateDegree (x : S) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, F.localDegree (F.f^[i] x)

theorem iterateDegree_succ (x : S) (n : ℕ) :
    F.iterateDegree x (n + 1) = F.iterateDegree x n * F.localDegree (F.f^[n] x) :=
  Finset.prod_range_succ _ n

/-- The least positive common multiple of all incoming iterate degrees.
The natural number 0 encodes infinite weight since Nat.sInf of the empty
set is 0. Including the zeroth iterate imposes only the divisor 1. -/
noncomputable def weight (y : S) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ (x : S) (n : ℕ), F.f^[n] x = y → F.iterateDegree x n ∣ m}

/-- Reciprocal of an infinite weight is zero. -/
noncomputable def orbifoldEuler : ℝ :=
  2 - ∑ y ∈ F.pcf.toFinset,
    (1 - if F.weight y = 0 then (0 : ℝ) else 1 / (F.weight y : ℝ))

def HyperbolicOrbifold : Prop := F.orbifoldEuler < 0

end ThurstonMap

/-- Rationality on the Riemann sphere. Continuity fixes the value at infinity
uniquely. Coprimality ensures that a zero of q is a pole. -/
def RationalOnSphere (R : OnePoint ℂ → OnePoint ℂ) : Prop :=
  Continuous R ∧ ∃ p q : Polynomial ℂ, q ≠ 0 ∧ IsCoprime p q ∧
    ∀ z : ℂ, R (z : OnePoint ℂ) =
      if q.eval z = 0 then ∞ else ((p.eval z / q.eval z : ℂ) : OnePoint ℂ)

/-- Orientation is checked on the finite chart. An orientation sign of a
homeomorphism between connected oriented surfaces is locally constant. -/
def PositiveMarking (a : S ≃ₜ OnePoint ℂ) : Prop :=
  let j := OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph
    ((↑) : ℂ → OnePoint ℂ)
  OrientedChart (a.toOpenPartialHomeomorph.trans j.symm)

/-- Thurston equivalence to a rational map, expressed by its commuting
square and an isotopy fixing the images of all postcritical points. -/
def Realizes (F : ThurstonMap S) (R : OnePoint ℂ → OnePoint ℂ) : Prop :=
  ∃ a b : S ≃ₜ OnePoint ℂ,
    PositiveMarking a ∧ PositiveMarking b ∧ RationalOnSphere R ∧
    SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P ∧
    ∀ x, R (b x) = a (F.f x)

def RationalRealization (F : ThurstonMap S) : Prop :=
  ∃ R, Realizes F R

end Thurston
