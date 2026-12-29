/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Extremal.ForwardBounds
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
open Teichmuller.Extremal
/-! # The Teichmüller metric, DH §3

We take one half the logarithm of the infimum over quasiconformal
representatives of the change of marking. In this normalization the
threshold is exp (2 δ). -/
open Surface Thurston Set
open scoped Manifold
noncomputable section
namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

namespace FiniteType

/-- Conformal changes of the two representatives preserve each admissible bound. -/
theorem represents_congr {M N M' N' : MarkedRiemannSurface S P}
    (h : TeichEquivalent M M') (k : TeichEquivalent N N') (K : ℝ) :
    RepresentsQC M N K ↔ RepresentsQC M' N' K := by
  constructor
  · intro r
    simpa only [one_mul,mul_one] using
      ((represents_of_equivalent h.symm).trans r).trans (represents_of_equivalent k)
  · intro r
    simpa only [one_mul,mul_one] using
      ((represents_of_equivalent h).trans r).trans (represents_of_equivalent k.symm)

theorem qcInf_congr {M N M' N' : MarkedRiemannSurface S P}
    (h : TeichEquivalent M M') (k : TeichEquivalent N N') :
    qcInf M N = qcInf M' N' := by
  unfold qcInf
  congr 1
  exact Set.ext (represents_congr h k)

/-- The distortion is well-defined on the original marked quotient. -/
def distance (x y : TeichmullerSpace S P) : ℝ :=
  Quotient.lift₂ (s₁ := TeichSetoid S P) (s₂ := TeichSetoid S P)
    (fun M N => Real.log (qcInf M N) / 2)
    (fun _ _ _ _ h k => by rw [qcInf_congr h k]) x y

theorem distance_mk (M N : MarkedRiemannSurface S P) :
    distance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N) = Real.log (qcInf M N) / 2 := rfl

end FiniteType

/-- Sphere notation used in §§3, 5, 7 and 8. -/
def extremalDistance (x y : TeichmullerSpace S P) : ℝ := Surface.FiniteType.distance x y

namespace FiniteType

theorem distance_sphere (_sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (x y : TeichmullerSpace S P) : distance x y = extremalDistance x y := rfl

section Markings
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted

/-- Optimal distortion at the QC infimum, attained in both marking directions.
At unit distortion we can realize the marking by a biholomorphism. The two
optimal maps need not have been selected as inverses of each other. -/
def ExtremalPair (M N : MarkedRiemannSurface S P) : Prop :=
  let D := Real.exp (2 * distance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N))
  (∀ K, LowerBound M N D K) ∧ RepresentsQC M N D ∧ RepresentsQC N M D ∧
    (D = 1 → TeichEquivalent M N)

/-- Threshold formulation of the extremal theorem (DH §3). -/
def ExtremalThreshold (M N : MarkedRiemannSurface S P) (K : ℝ) : Prop :=
  let D := Real.exp (2 * distance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N))
  LowerBound M N D K ∧ (D ≤ K → RepresentsQC M N K)

variable (pair : ∀ M N : MarkedRiemannSurface S P, ExtremalPair M N)
include pair

theorem extremal_threshold (M N : MarkedRiemannSurface S P) (K : ℝ) :
    ExtremalThreshold M N K := by
  refine ⟨(pair M N).1 K, fun h => ?_⟩
  obtain ⟨f,q,o,i⟩ := (pair M N).2.1
  exact ⟨f,q.mono h,o,i⟩

theorem distance_self_of_extremal (x : TeichmullerSpace S P) : distance x x = 0 := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  have h := (pair M M).1 1 (Homeomorph.refl M.X) (RingQC.refl M.X)
    ⟨ContinuousMap.HomotopyRel.refl M.f.toContinuousMap P, fun _ => M.f.isHomeomorph⟩
  obtain ⟨_,q,_⟩ := (pair M M).2.1
  have e := le_antisymm h q.1
  rw [Real.exp_eq_one_iff] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

private theorem distance_le_reverse (x y : TeichmullerSpace S P) :
    distance x y ≤ distance y x := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) y
  obtain ⟨f,q,_,i⟩ := (pair N M).2.2.1
  exact le_of_mul_le_mul_left (Real.exp_le_exp.mp ((pair M N).1 _ f q i))
    (by norm_num : (0 : ℝ) < 2)

theorem distance_comm_of_extremal (x y : TeichmullerSpace S P) :
    distance x y = distance y x :=
  le_antisymm (distance_le_reverse pair x y) (distance_le_reverse pair y x)

theorem distance_triangle_of_extremal (x y z : TeichmullerSpace S P) :
    distance x z ≤ distance x y + distance y z := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) y
  obtain ⟨L,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) z
  obtain ⟨f,q,_,i⟩ := (pair M N).2.1
  obtain ⟨g,r,_,j⟩ := (pair N L).2.1
  have b := (pair M L).1 _ (f.trans g) (q.trans r) ((i.postcomp g).trans j)
  rw [← Real.exp_add, ← mul_add] at b
  exact le_of_mul_le_mul_left (Real.exp_le_exp.mp b) (by norm_num : (0 : ℝ) < 2)

theorem eq_of_distance_zero_of_extremal {x y : TeichmullerSpace S P}
    (e : distance x y = 0) : x = y := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) y
  apply TeichmullerSpace.mk_eq_mk.mpr
  apply (pair M N).2.2.2
  change distance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N) = 0 at e
  rw [e,mul_zero,Real.exp_zero]

theorem metric_of_extremal :
    ∃ m : MetricSpace (TeichmullerSpace S P),
      ∀ x y : TeichmullerSpace S P, @dist _ m.toDist x y = distance x y := by
  let m : MetricSpace (TeichmullerSpace S P) := {
    dist := distance
    dist_self := distance_self_of_extremal pair
    dist_comm := distance_comm_of_extremal pair
    dist_triangle := distance_triangle_of_extremal pair
    eq_of_dist_eq_zero := eq_of_distance_zero_of_extremal pair }
  exact ⟨m, fun _ _ => rfl⟩

omit pair in
/-- Logical comparison with v14 for each fixed marked surface. This proof
uses neither the external extremal theorem nor any metric axiom. -/
theorem extremalPair_iff :
    (∀ M N : MarkedRiemannSurface S P, ExtremalPair M N) ↔
    (∃ m : MetricSpace (TeichmullerSpace S P),
      ∀ x y : TeichmullerSpace S P, @dist _ m.toDist x y = distance x y) ∧
    (∀ (M N : MarkedRiemannSurface S P) K, ExtremalThreshold M N K) := by
  refine ⟨fun h => ⟨metric_of_extremal h,extremal_threshold h⟩,?_⟩
  rintro ⟨⟨m,dist_eq⟩,old⟩ M N
  let := m
  refine ⟨fun K => (old M N K).1, (old M N _).2 le_rfl, (old N M _).2 ?_, ?_⟩
  · rw [← dist_eq,← dist_eq,dist_comm]
  · intro one
    rw [Real.exp_eq_one_iff, mul_eq_zero] at one
    have zero := one.resolve_left (by norm_num)
    rw [← dist_eq] at zero
    exact TeichmullerSpace.mk_eq_mk.mp (dist_eq_zero.mp zero)

end Markings
end FiniteType

end Surface
end
