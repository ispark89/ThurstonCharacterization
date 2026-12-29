/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import DouadyHubbard.Section05
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section
/-! # DH §3(i). Completeness of the Teichmüller metric

The proof uses the compactness criterion of §7 and the isometric
cover of moduli. Neither a fixed point nor an orbifold hypothesis is needed.
-/
open Surface Thurston Set Filter Topology
noncomputable section
namespace DouadyHubbard
open Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  (F : ThurstonMap S)

local instance : MetricSpace (TeichmullerSpace S F.P) := teichMetric F
local instance : TopologicalSpace (Moduli F) := moduliTopology F

/-- All points of a Cauchy sequence have bounded weight, hence their
projections lie in a common compact subset of moduli. -/
theorem cauchy_compact_moduli (hp : 3 ≤ F.P.ncard)
    {u : ℕ → TeichmullerSpace S F.P} (hu : CauchySeq u) :
    ∃ K : Set (Moduli F), IsCompact K ∧ ∀ n, proj F (u n) ∈ K := by
  obtain ⟨R,_,bound⟩ := cauchySeq_bdd hu
  obtain ⟨K,hK,pre⟩ := proposition_7_3_b (P := F.P) F.sphere F.pcf hp
    (teichMetric_dist F) (W (u 0) + 2 * R)
  refine ⟨K,hK,fun n => (pre _).mp ?_⟩
  have h := (abs_sub_le_iff.mp
    (proposition_7_3_a (P := F.P) F.sphere F.pcf hp (u n) (u 0))).1
  rw [← teichMetric_dist F] at h
  linarith [bound n 0]

/-- The completeness assertion of DH §3(i) for the marked sphere. -/
theorem teichMetric_complete : CompleteSpace (TeichmullerSpace S F.P) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  rcases le_total F.P.ncard 3 with hp | hp
  · let := three_points_rigid F hp
    have t : Tendsto (fun _ : ℕ => u 0) atTop (𝓝 (u 0)) := tendsto_const_nhds
    exact ⟨u 0,t.congr' (Eventually.of_forall fun n => Subsingleton.elim (u 0) (u n))⟩
  obtain ⟨K,hK,mem⟩ := cauchy_compact_moduli F hp hu
  exact cauchy_of_compact_projection (External.pure_cover F).2.1
    (projection_onto F) (projection_trans F) hu hK mem

end DouadyHubbard
end
