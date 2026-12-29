/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Rational
public import TeichmullerSpace.Positive
public import TeichmullerSpace.Factorization

@[expose] public section

/-! # Rational realizations give actual fixed points of the pullback -/
open Surface
namespace Thurston
open Sphere
open scoped Thurston.Sphere

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {F : ThurstonMap S}

/-- The marked Riemann sphere with the specified marking. -/
noncomputable def PositiveMarking.marked {a : S ≃ₜ Y} (ha : PositiveMarking a)
    (P : Set S) : MarkedRiemannSurface S P where
  X := Y
  secondCountable := a.symm.secondCountableTopology
  f := a
  orientation := ha.oriented

/-- The target marking of a commuting square represents a fixed point. -/
theorem PositiveMarking.fixedPoint [CompactSpace S] {R : Y → Y} {a b : S ≃ₜ Y}
    (ha : PositiveMarking a) (hr : RationalOnSphere R)
    (hb : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P)
    (comm : ∀ x, R (b x) = a (F.f x)) :
    Function.IsFixedPt F.sigma (TeichmullerSpace.mk (ha.marked F.P)) := by
  apply (F.sigma_graph _ _).mp
  exact ⟨ha.marked F.P, ha.marked F.P, rfl, rfl, b, R, hb, hr.mdifferentiable, comm⟩

theorem RationalRealization.holomorphic (h : RationalRealization F) :
    HasHolomorphicRealization F.f F.P := by
  obtain ⟨R, a, b, ha, _, hr, hb, comm⟩ := h
  exact ⟨ha.marked F.P, b, R, hb, hr.mdifferentiable, comm⟩

theorem RationalRealization.fixedPoint [CompactSpace S] (h : RationalRealization F) :
    ∃ τ, Function.IsFixedPt F.sigma τ :=
  F.fixedPoint_iff_holomorphic.mpr h.holomorphic

end Thurston
