/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.InverseRing
public import Foundations.TeichmullerSpaces.Extremal.ExtremalReduction

@[expose] public section
open Surface Surface.FiniteType
/-! # One-sided representatives and the extremal threshold -/
open Surface Thurston Set Filter Topology
noncomputable section
namespace Teichmuller.Extremal
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N R : MarkedRiemannSurface S P} {K L : ℝ}

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted

theorem _root_.Surface.FiniteType.RepresentsQC.trans (a : RepresentsQC M N K) (b : RepresentsQC N R L) :
    RepresentsQC M R (K*L) := by
  obtain ⟨g,q,gm,i⟩ := a
  obtain ⟨h,r,hn,j⟩ := b
  refine ⟨g.trans h,q.trans r,?_,(i.postcomp h).trans j⟩
  apply (marking_iff _).mpr
  intro c hc
  apply (orientedChart_iff _).mpr
  intro k hk x hx cx
  let d := (M.f.trans g).trans N.f.symm
  let a := chartAt ℂ (g (M.f x))
  have eq (y) : N.f (d y) = g (M.f y) := N.f.apply_symm_apply _
  have n := (marking_iff _).mp N.orientation a (chart_mem_atlas _ _)
  have m := (marking_iff _).mp gm a (chart_mem_atlas _ _)
  have nh := (marking_iff _).mp hn c hc
  have ag : g (M.f x) ∈ a.source := mem_chart_source _ _
  have an : N.f (d x) ∈ a.source := by rw [eq]; exact ag
  have ch : h (N.f (d x)) ∈ c.source := by rw [eq]; exact cx.2
  have first := (orientedChart_iff _).mp n (chartAt Plane (d x))
    (chart_mem_atlas _ _) (d x) (mem_chart_source _ _) ⟨trivial,an⟩
  have second := (orientedChart_iff _).mp nh (chartAt Plane (d x))
    (chart_mem_atlas _ _) (d x) (mem_chart_source _ _) ⟨trivial,ch⟩
  apply ((orientedChart_iff _).mp m k hk x hx ⟨trivial,ag⟩).trans
  apply ((first.symm.trans second).chart d.toOpenPartialHomeomorph (q := x) trivial rfl).congr
  · exact Eventually.of_forall fun y => congrArg a (eq y)
  · exact Eventually.of_forall fun y => congrArg (c ∘ h) (eq y)

theorem _root_.Surface.FiniteType.RepresentsQC.one_le (h : RepresentsQC M N K) : 1 ≤ K := by
  obtain ⟨_,r,_⟩ := h
  exact r.1

theorem _root_.Surface.FiniteType.RepresentsQC.mono (h : RepresentsQC M N K) (le : K ≤ L) :
    RepresentsQC M N L := by
  obtain ⟨g,r,o,i⟩ := h
  exact ⟨g,r.mono le,o,i⟩

/-- This is an infimum over maps. Its definition uses no height spectrum. -/
def qcInf (M N : MarkedRiemannSurface S P) : ℝ :=
  sInf {K | RepresentsQC M N K}

theorem _root_.Surface.FiniteType.RepresentsQC.inf_le (h : RepresentsQC M N K) : qcInf M N ≤ K :=
  csInf_le ⟨1,fun _ e => RepresentsQC.one_le e⟩ h

theorem _root_.Surface.FiniteType.RepresentsQC.one_le_inf (h : RepresentsQC M N K) : 1 ≤ qcInf M N :=
  le_csInf ⟨K,h⟩ fun _ e => RepresentsQC.one_le e

theorem qcInf_comm (M N : MarkedRiemannSurface S P) : qcInf M N = qcInf N M := by
  unfold qcInf
  congr 1
  exact Set.ext fun _ => representsQC_comm

theorem extremal_negative_of_forward [HasStraightening S] [CompactSpace S] (fin : P.Finite) (neg : Negative S P)
    (f : RepresentsQC M N L) (w : HeightWitness M N L) : HeightExtremalPair M N :=
  extremal_negative_of_tests fin neg M N f f.symm w

end Teichmuller.Extremal
end
