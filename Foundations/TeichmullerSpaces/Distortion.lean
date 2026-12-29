/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.FiniteType
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! # Common geometric conventions for DH §§2–8

Everything here uses the original marked quotient. A cylinder of modulus h is
the horizontal strip of height h modulo translation by 1. The core goes once
around an essential class. Allowing holomorphic maps into the punctured
surface measures the modulus of the cyclic cover. Requiring embeddings
measures reciprocal extremal length instead. See the definitions below.
-/
open Surface Thurston Set
open scoped Manifold
noncomputable section
namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- The real axis parametrizes an embedded representative once, even
when the map on the entire cylinder need not be injective. -/
def RepresentsCylinder (M : MarkedRiemannSurface S P) (C : Set S)
    (embedded : Bool) (h : ℝ) : Prop :=
  letI := M.topology
  letI := M.charted
  0 < h ∧ ∃ u : ℂ → M.X,
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (strip h) ∧
    (∀ z ∈ strip h, u z ∉ M.f '' P) ∧
    (∀ z ∈ strip h, u (z + 1) = u z) ∧
    (∀ x y : ℝ, u x = u y → ∃ n : ℤ, x = y + n) ∧
    CurveIsotopic P C (Set.range fun t : ℝ => M.f.symm (u t)) ∧
    (embedded = true → ∀ z ∈ strip h, ∀ w ∈ strip h, u z = u w → ∃ n : ℤ, z = w + n)

/-- Taking the supremum over all representatives makes this a function of the quotient. -/
def cylinderHeight (τ : TeichmullerSpace S P) (C : Set S) (embedded : Bool) : ℝ :=
  sSup {h : ℝ | ∃ M : MarkedRiemannSurface S P,
    TeichmullerSpace.mk M = τ ∧ RepresentsCylinder M C embedded h}

/-- DH's metric on the disc is |dz|/(1-|z|²), of curvature −4.
The translation length of z ↦ z+1 on a strip of height h is π/(2h). -/
def geodesicLength (τ : TeichmullerSpace S P) (C : Set S) : ℝ :=
  Real.pi / (2 * cylinderHeight τ C false)

def logWeight (τ : TeichmullerSpace S P) (C : Set S) : ℝ :=
  -Real.log (geodesicLength τ C)

namespace FiniteType

/-- Kerckhoff's formula on a finite type surface, including the torus
without punctures. The extra zero accommodates rigid surfaces. -/
def heightDistance (x y : TeichmullerSpace S P) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ C, Essential P C ∧
    r = Real.log (cylinderHeight x C true / cylinderHeight y C true) / 2})

section Distortion
variable {X Y Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {K L : ℝ} {f : X ≃ₜ Y} {g : Y ≃ₜ Z}

theorem RingQC.mono (q : RingQC K f) (h : K ≤ L) : RingQC L f := by
  refine ⟨q.1.trans h, fun A => ?_⟩
  obtain ⟨B,e,lo,hi⟩ := q.2 A
  have pos : 0 ≤ A.modulus := (div_pos A.hpos A.cpos).le
  exact ⟨B,e,(div_le_div_of_nonneg_left pos (zero_lt_one.trans_le q.1) h).trans lo,
    hi.trans (mul_le_mul_of_nonneg_right h pos)⟩

/-- The two modulus estimates compose without a regularity assumption on derivatives. -/
theorem RingQC.trans (p : RingQC K f) (q : RingQC L g) : RingQC (K * L) (f.trans g) := by
  refine ⟨one_le_mul_of_one_le_of_one_le p.1 q.1, fun A => ?_⟩
  obtain ⟨B,e,lo,hi⟩ := p.2 A
  obtain ⟨C,d,lo',hi'⟩ := q.2 B
  have hL : 0 ≤ L := zero_le_one.trans q.1
  refine ⟨C,?_,?_,?_⟩
  · rw [d,e,Set.image_image]
    rfl
  · rw [← div_div]
    exact (div_le_div_of_nonneg_right lo hL).trans lo'
  · rw [mul_comm K L,mul_assoc]
    exact hi'.trans (mul_le_mul_of_nonneg_left hi hL)

theorem RingQC.refl (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] :
    RingQC 1 (Homeomorph.refl X) := by
  refine ⟨le_rfl, fun A => ⟨A,?_,?_,?_⟩⟩
  · exact (Set.image_id _).symm
  · rw [div_one]
  · rw [one_mul]

end Distortion

section Markings
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted

/-- A lower bound for the modulus distortion in a relative marking class. -/
def LowerBound (M N : MarkedRiemannSurface S P) (D K : ℝ) : Prop :=
  ∀ h : M.X ≃ₜ N.X, RingQC K h →
    SurfaceIsotopicRel (M.f.trans h).toContinuousMap N.f.toContinuousMap P → D ≤ K

/-- An orientation-preserving representative with the specified distortion bound. -/
def RepresentsQC (M N : MarkedRiemannSurface S P) (K : ℝ) : Prop :=
  ∃ h : M.X ≃ₜ N.X, RingQC K h ∧ IsOrientationPreservingMarking (M.f.trans h) ∧
    SurfaceIsotopicRel (M.f.trans h).toContinuousMap N.f.toContinuousMap P

/-- Optimal distortion at the Kerckhoff value, attained in both marking directions.
At unit distortion we can realize the marking by a biholomorphism. The two
optimal maps need not have been selected as inverses of each other. -/
def HeightExtremalPair (M N : MarkedRiemannSurface S P) : Prop :=
  let D := Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N))
  (∀ K, LowerBound M N D K) ∧ RepresentsQC M N D ∧ RepresentsQC N M D ∧
    (D = 1 → TeichEquivalent M N)

end Markings
end FiniteType
end Surface
end
