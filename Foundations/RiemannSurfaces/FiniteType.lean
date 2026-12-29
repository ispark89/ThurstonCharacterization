/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import TeichmullerSpace
public import Mathlib.Topology.Covering.Basic

@[expose] public section
/-! # Compactifications of orientable surfaces of finite type

The underlying surface is compact without boundary. Punctures are
recorded separately. Only hyperbolic results require negative Euler
characteristic. Curves are unoriented embedded circles.
-/
open Surface Thurston Set Topology
open scoped Manifold
noncomputable section
namespace Surface

def strip (h : ℝ) : Set ℂ := {z | |z.im| < h / 2}

namespace FiniteType
variable {S : Type} [TopologicalSpace S] {P C : Set S}

/-- A sphere homeomorphism also certifies genus zero. -/
def Negative (S : Type) [TopologicalSpace S] (P : Set S) : Prop :=
  (Nonempty (S ≃ₜ OnePoint ℂ) ∧ 3 ≤ P.ncard) ∨
    ∃ g : ℕ, HasTopologicalGenus S g ∧ IsHyperbolicType g P.ncard

def Shrinkable (P C : Set S) : Prop :=
  ∃ p : S, ∀ V ∈ 𝓝 p, ∃ u : S ≃ₜ S, SurfaceIsotopicRel u.toContinuousMap
    (Homeomorph.refl S).toContinuousMap P ∧ Set.MapsTo u C V

open Classical in
/-- Use the two-sided puncture criterion only in genus zero. In higher
genus exclude curves movable into arbitrarily small neighborhoods of one
point by ambient isotopy relative to P. The point may be a puncture. -/
def Essential (P C : Set S) : Prop :=
  Nonempty (C ≃ₜ Circle) ∧ Disjoint C P ∧
    (if Nonempty (S ≃ₜ OnePoint ℂ) then
       ∀ x ∉ C, ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧
         a ∈ connectedComponentIn Cᶜ x ∧ b ∈ connectedComponentIn Cᶜ x
     else ¬ Shrinkable P C)

theorem essential_sphere (sphere : Nonempty (S ≃ₜ OnePoint ℂ)) :
    Essential P C ↔ EssentialCurve P C := by
  simp only [Essential,ite_eq_left sphere,EssentialCurve]

theorem essential_other (h : ¬ Nonempty (S ≃ₜ OnePoint ℂ)) :
    Essential P C ↔ Nonempty (C ≃ₜ Circle) ∧ Disjoint C P ∧ ¬ Shrinkable P C := by
  simp only [Essential,ite_eq_right h]

variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] {P' : Set X}

structure Cylinder (P : Set X) where
  h : ℝ
  c : ℝ
  hpos : 0 < h
  cpos : 0 < c
  g : ℂ → X
  hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (strip h)
  avoids : ∀ z ∈ strip h, g z ∉ P
  embedded : ∀ z ∈ strip h, ∀ w ∈ strip h,
    g z = g w ↔ ∃ k : ℤ, z = w + (k : ℂ) * (c : ℂ)

def Cylinder.region (A : Cylinder P') : Set X := A.g '' strip A.h

def Cylinder.core (A : Cylinder P') : Set X := Set.range (fun x : ℝ => A.g x)

def Cylinder.modulus (A : Cylinder P') : ℝ := A.h / A.c

/-- The two-sided modulus condition. The orientation of a marking or
of a solution of the Beltrami equation is specified separately. -/
def RingQC (K : ℝ) (e : X ≃ₜ Z) : Prop :=
  1 ≤ K ∧ ∀ A : Cylinder (∅ : Set X), ∃ B : Cylinder (∅ : Set Z),
    B.region = e '' A.region ∧ A.modulus / K ≤ B.modulus ∧ B.modulus ≤ K * A.modulus

end FiniteType
end Surface
end
