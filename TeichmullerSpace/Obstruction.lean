/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Positivity
public import TeichmullerSpace.ThurstonMap

@[expose] public section

/-!
# Multicurves, Thurston matrices and the characterization problem

Curves are unparametrized subsets. Components are counted before passing to
isotopy classes. This keeps distinct parallel lifts in the same matrix entry.
The two propositions at the end state the research goals.
-/

open Surface

namespace Thurston

variable {S : Type} [TopologicalSpace S]

/-- An unparametrized embedded circle with at least two marked points on
each side. On the sphere this excludes inessential and peripheral curves. -/
def EssentialCurve (P C : Set S) : Prop :=
  Nonempty (C ≃ₜ Circle) ∧ Disjoint C P ∧
  ∀ x ∉ C, ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧
    a ∈ connectedComponentIn Cᶜ x ∧ b ∈ connectedComponentIn Cᶜ x

/-- Ambient isotopy of unoriented curves relative to the marked set. -/
def CurveIsotopic (P C D : Set S) : Prop :=
  ∃ h : S ≃ₜ S, SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap
    h.toContinuousMap P ∧ h '' C = D

/-- The size is part of the type, so its matrices are indexed by Fin n. -/
structure Multicurve (P : Set S) (n : ℕ) where
  nonempty : 0 < n
  curve : Fin n → Set S
  essential : ∀ i, EssentialCurve P (curve i)
  disjoint : ∀ i j, i ≠ j → Disjoint (curve i) (curve j)
  distinct : ∀ i j, i ≠ j → ¬ CurveIsotopic P (curve i) (curve j)

variable [ChartedSpace Plane S] {F : ThurstonMap S} {n : ℕ}

/-- The component D belongs to the full preimage of C. We test essentiality
after forgetting the points of F⁻¹(P) outside P. -/
def EssentialLift (F : ThurstonMap S) (C D : Set S) : Prop :=
  (∃ x ∈ F.f ⁻¹' C, connectedComponentIn (F.f ⁻¹' C) x = D) ∧
    EssentialCurve F.P D

/-- The only additional data are finite enumerations of the actual essential
components and their positive degrees, checked on every fiber. The equation
for membership rules out omitting or adding components. -/
structure StableMulticurve (F : ThurstonMap S) (n : ℕ) extends Multicurve F.P n where
  lifts : Fin n → Finset (Set S)
  mem_lifts : ∀ j D, D ∈ lifts j ↔ EssentialLift F (curve j) D
  stable : ∀ j, ∀ D ∈ lifts j, ∃ i, CurveIsotopic F.P D (curve i)
  degree : Fin n → Set S → ℕ
  degree_pos : ∀ j, ∀ D ∈ lifts j, 0 < degree j D
  fiber_card : ∀ j, ∀ D ∈ lifts j, ∀ y ∈ curve j,
    (D ∩ F.f ⁻¹' {y}).ncard = degree j D

namespace StableMulticurve

/-- Column j is the pullback of the jth curve. -/
noncomputable def matrix (Γ : StableMulticurve F n) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => ∑ D ∈ (Γ.lifts j).filter (fun D => CurveIsotopic F.P D (Γ.curve i)),
    (1 : ℝ) / (Γ.degree j D : ℝ)

theorem matrix_nonneg (Γ : StableMulticurve F n) (i j : Fin n) :
    0 ≤ Γ.matrix i j := by
  classical
  unfold matrix
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- Complexify the real matrix before taking its spectral radius. -/
noncomputable def radius (Γ : StableMulticurve F n) :=
  spectralRadius ℂ (Γ.matrix.map (algebraMap ℝ ℂ))

end StableMulticurve

def HasObstruction (F : ThurstonMap S) : Prop :=
  ∃ (n : ℕ) (Γ : StableMulticurve F n), 1 ≤ Γ.radius

theorem noObstruction_iff (F : ThurstonMap S) :
    ¬ HasObstruction F ↔ ∀ (n : ℕ) (Γ : StableMulticurve F n), Γ.radius < 1 := by
  simp only [HasObstruction, not_exists, not_le]

/-- Research goal, Douady–Hubbard Theorem 1, existence criterion. -/
def Characterization : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [CompactSpace X] [ChartedSpace Plane X] [OrientedSurface X]
    (G : ThurstonMap X), G.HyperbolicOrbifold →
      (RationalRealization G ↔ ¬ HasObstruction G)

/-- Research goal, uniqueness up to Möbius conjugacy. A rational homeomorphism
of the sphere is a Möbius transformation. -/
def Rigidity : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [CompactSpace X] [ChartedSpace Plane X] [OrientedSurface X]
    (G : ThurstonMap X), G.HyperbolicOrbifold →
      ∀ R T, Realizes G R → Realizes G T →
        ∃ h : OnePoint ℂ ≃ₜ OnePoint ℂ, RationalOnSphere h ∧
          ∀ z, h (R z) = T (h z)

end Thurston
