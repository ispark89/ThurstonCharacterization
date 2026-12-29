/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Extremal.ForwardBounds

@[expose] public section
open Teichmuller.Extremal
open Surface Thurston Set
open scoped Manifold
noncomputable section
namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

open Classical in
/-- The two-sided form of extremality, only for distinct marked classes.
In negative Euler characteristic the candidate L is not defined by any
heightDistance. The sharp tests approach L from below. For the remaining
topological types retain the two bounds at the prescribed heightDistance. -/
def _root_.Surface.FiniteType.SharpRepresentatives (M N : MarkedRiemannSurface S P) : Prop :=
  if Surface.FiniteType.Negative S P then
    ∃ L, Surface.FiniteType.RepresentsQC M N L ∧ Surface.FiniteType.RepresentsQC N M L ∧ Teichmuller.Extremal.HeightWitness M N L
  else
    let D := Real.exp (2 * Surface.FiniteType.heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N))
    (∀ K, Surface.FiniteType.LowerBound M N D K) ∧ Surface.FiniteType.RepresentsQC M N D ∧ Surface.FiniteType.RepresentsQC N M D

open Classical in
/-- Only the forward extremal problem. In negative Euler characteristic
the height tests approach the proposed constant from below. The other
types retain the lower bound for arbitrary competitors. -/
def _root_.Surface.FiniteType.ForwardSharp (M N : MarkedRiemannSurface S P) : Prop :=
  if Surface.FiniteType.Negative S P then
    ∃ L, Surface.FiniteType.RepresentsQC M N L ∧ Teichmuller.Extremal.HeightWitness M N L
  else
    let D := Real.exp (2 * Surface.FiniteType.heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N))
    (∀ K, Surface.FiniteType.LowerBound M N D K) ∧ Surface.FiniteType.RepresentsQC M N D

theorem _root_.Surface.FiniteType.ForwardSharp.both {M N : MarkedRiemannSurface S P} (h : Surface.FiniteType.ForwardSharp M N) :
    Surface.FiniteType.SharpRepresentatives M N := by
  unfold Surface.FiniteType.SharpRepresentatives
  unfold Surface.FiniteType.ForwardSharp at h
  split
  · rename_i neg
    rw [ite_eq_left neg] at h
    obtain ⟨L,f,w⟩ := h
    exact ⟨L,f,f.symm,w⟩
  · rename_i neg
    rw [ite_eq_right neg] at h
    exact ⟨h.1,h.2,h.2.symm⟩

end Surface
end
