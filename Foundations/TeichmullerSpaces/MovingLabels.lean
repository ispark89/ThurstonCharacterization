/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.ChartMotion
public import Foundations.TeichmullerSpaces.Labels

@[expose] public section
open Teichmuller.Extremal
/-! # Continuity of the labelled projection

Continuous point evaluations yield continuous normalized label positions.
Lift these coordinates through one chart, then forget the marking class. -/
open Surface Thurston Filter Topology
noncomputable section
namespace Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]

theorem continuous_labels (F : ThurstonMap S) (hp : 3 ≤ F.P.ncard)
    {E : Type} [TopologicalSpace E] (a : E → SphereMarking S) (t : E)
    (h : ∀ x : S, ContinuousAt (fun z => (a z).val x) t) :
    letI := moduliTopology F
    ContinuousAt (fun w => proj F (markedPoint F (a w))) t := by
  let := teichMetric F
  let := teichAtlas F
  let := moduliTopology F
  let u := markedPoint F ∘ a
  let z (w : E) := chartAt (LabelSpace F) (u w) (u w)
  have cz : ContinuousAt z t := continuous_positions F hp a h
  let e := chartAt (LabelSpace F) (u t)
  have mem : z t ∈ e.target := e.map_source (mem_chart_source _ _)
  have cp : Continuous (proj F) := continuous_coinduced_rng
  have lift : ContinuousAt (e.symm ∘ z) t := (e.symm.continuousAt mem).comp cz
  apply (cp.continuousAt.comp lift).congr_of_eventuallyEq
  obtain ⟨o⟩ := Labels.order_exists F hp
  filter_upwards [cz.eventually (e.open_target.eventually_mem mem)] with w hw
  have src : Labels.Realizes o (z w) (u w) := o.repr (u w) (u w) (mem_chart_source _ _)
  have tgt : Labels.Realizes o (e (e.symm (z w))) (e.symm (z w)) :=
    o.repr (u t) _ (e.map_target hw)
  rw [e.right_inv hw] at tgt
  exact src.same tgt

end Surface
end
