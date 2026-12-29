/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.FiniteCotangent
public import DouadyHubbard.Monodromy
public import Foundations.TeichmullerSpaces.MetricTools

@[expose] public section
/-! # Local contraction on a finite covering

Use the cotangent estimate for one map, applied to the composite square.
The local rate follows from the one-surface tangent norm. Strictness for the second
iterate and the uniform estimate over moduli are proved here. -/
open Surface Thurston Thurston.Sphere Set Function Filter Topology
open scoped Thurston.Sphere OnePoint Manifold
noncomputable section
namespace DouadyHubbard
open Surface
open SphereQuadratic Intermediate

section
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  (F : ThurstonMap S)
local instance metricLocal : MetricSpace (TeichmullerSpace S F.P) := teichMetric F
local instance topologyLocal : TopologicalSpace (Moduli F) := moduliTopology F

/-- The marking set is exposed so that this lemma also works for an
iterate, even if its marked set is only propositionally equal to P. -/
theorem rate_from_square (G : ThurstonMap S) {P : Set S} (eq : G.P = P)
    (u : TeichmullerSpace S P → TeichmullerSpace S P)
    (graph : ∀ x y, PullbackRel G.f x y ↔ u x = y)
    (A C : Frame S) (R : Y → Y) (sq : Square G A C R)
    (k : ℝ) (hk : 0 ≤ k) (lt : k < 1)
    (bd : ∀ (q : Q (C.a '' P)) (r : Q (A.a '' P)), Push R q r → dhNorm r ≤ k * dhNorm q) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ a b,
      extremalDistance a (TeichmullerSpace.mk (A.pos.marked P)) < δ →
      extremalDistance b (TeichmullerSpace.mk (A.pos.marked P)) < δ →
      extremalDistance (u a) (u b) ≤ l * extremalDistance a b := by
  subst P
  have e : u = G.sigma := funext fun x => (graph x _).mp ((G.sigma_graph _ _).mpr rfl)
  subst u
  exact ⟨(1+k)/2, by linarith, by linarith, Surface.FiniteType.square_rate G A C R sq hk bd _ (by linarith)⟩

theorem graph_of_agrees (G : ThurstonMap S) {P : Set S} (eq : G.P = P)
    (u : TeichmullerSpace S P → TeichmullerSpace S P)
    (ag : ∀ x, PullbackRel G.f x (u x)) : ∀ x y, PullbackRel G.f x y ↔ u x = y := by
  subst P
  intro x y
  rw [G.sigma_graph, (G.sigma_graph x _).mp (ag x)]

/-- Realize the composite by an actual branched cover with the same labels. -/
theorem composite_graph :
    ∃ G : ThurstonMap S, G.f = F.f ∘ F.f ∧ G.P = F.P ∧
      ∀ x y, PullbackRel G.f x y ↔ (F.sigma ∘ F.sigma) x = y := by
  obtain ⟨G,hf,_,_,hp⟩ := Composition.next_map F F (k:=1) (by simp)
    (by funext x; simp [ThurstonMap.iterateDegree])
  refine ⟨G,hf,hp,graph_of_agrees G hp _ ?_⟩
  intro x
  rw [hf]
  exact iterate_graph F 2 x

theorem second_rate (hyp : F.HyperbolicOrbifold) : LocalRate (F.sigma ∘ F.sigma) := by
  obtain ⟨G,hf,hp,graph⟩ := composite_graph F
  intro x
  obtain ⟨a,ha,rfl⟩ := sphere_representative F x
  obtain ⟨b,hb,R,_,r,eq⟩ := proposition_2_2 F ha
  obtain ⟨c,hc,T,_,t,eq'⟩ := proposition_2_2 F hb
  let A : Frame S := ⟨a,ha⟩
  let B : Frame S := ⟨b,hb⟩
  let C : Frame S := ⟨c,hc⟩
  have sq : Square F A B R := ⟨r,eq⟩
  have st : Square F B C T := ⟨t,eq'⟩
  obtain ⟨k,h0,h1,bd⟩ := (proposition_3_3 F A B R sq).2 hyp C T st
  have both : Square G A C (R ∘ T) := by
    refine ⟨(sq.comp_degree st).1,fun z => ?_⟩
    rw [Function.comp_apply, st.2, sq.2, hf]
    rfl
  simp only [teichMetric_dist F]
  exact rate_from_square G hp _ graph A C _ both k h0 h1 bd

end

end DouadyHubbard
