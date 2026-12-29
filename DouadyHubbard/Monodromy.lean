/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.MarkedCover

@[expose] public section
open Surface Thurston Set Function Filter Topology
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace DouadyHubbard
open Surface
open Intermediate SphereQuadratic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  (F : ThurstonMap S)

attribute [local instance] metricMonodromy
local instance topologyMonodromy : TopologicalSpace (Moduli F) := moduliTopology F


omit [CompactSpace S] in
/-- The standard covering by Teichmüller space of the labelled sphere,
with transitive pure change of marking on each fiber. -/
theorem External.pure_cover :
    PreconnectedSpace (TeichmullerSpace S F.P) ∧ IsCoveringMap (proj F) ∧
    ∀ x y, proj F x = proj F y → ∃ a : PureMark F.P, a.act x = y := by
  let : CompactSpace S := F.sphere.some.symm.compactSpace
  exact ⟨teich_preconnected F, projection_cover F (Labels.fiber F) (Labels.local_inj F), Labels.fiber F⟩

omit [CompactSpace S] in
theorem projection_trans : TransitiveOver (proj F) := by
  intro x y h
  obtain ⟨a,ha⟩ := (External.pure_cover F).2.2 x y h
  exact ⟨a.deck F,a.over F,ha⟩

omit [CompactSpace S] in
/-- The re-markings upstairs and downstairs need not be isotopic. -/
theorem intertwine {f : S → S} {u : TeichmullerSpace S F.P → TeichmullerSpace S F.P}
    (graph : ∀ x y, PullbackRel f x y ↔ u x = y) (a b : PureMark F.P)
    (sq : ∀ z, a.a (f z) = f (b.a z)) (x : TeichmullerSpace S F.P) :
    u (a.act x) = b.act (u x) := by
  obtain ⟨M,N,hM,hN,c,g,hi,hg,e⟩ := (graph x (u x)).mpr rfl
  let := M.topology
  let := N.topology
  let := (MarkingTransport.rebase a.a a.pos.pull F.P M).topology
  let := (MarkingTransport.rebase b.a b.pos.pull F.P N).topology
  apply (graph _ _).mp
  refine ⟨MarkingTransport.rebase a.a a.pos.pull F.P M,
    MarkingTransport.rebase b.a b.pos.pull F.P N, congrArg a.act hM, congrArg b.act hN,
    b.a.trans c, g, hi.precomposeHomeo b.a b.maps, hg, fun z => ?_⟩
  exact (e (b.a z)).trans (congrArg M.f (sq z).symm)

theorem finite_branches (G : ThurstonMap S) (eq : G.P = F.P)
    (u : TeichmullerSpace S F.P → TeichmullerSpace S F.P)
    (graph : ∀ x y, PullbackRel G.f x y ↔ u x = y) : FiniteBranches (proj F) u := by
  obtain ⟨code, matchCode⟩ := External.marked_monodromy F.sphere (show F.P.Finite from F.pcf)
    G.f G.degree (by have := G.degree_ge_two; omega) G.continuous
    (by rw [← eq]; exact G.covering_off_P)
    (by rw [← eq]; exact fun _ hx => G.card_fiber_off_P hx) G.fiber_finite
    (by rw [← eq]; exact G.mapsTo_P) (fun x => ⟨_,G.model x⟩)
  refine finite_of_codes (PureMark.deck F) code (External.pure_cover F).2.2 ?_
  intro a c h x
  obtain ⟨b,sq⟩ := matchCode a c h
  let m : PureMark F.P := ⟨c.a.trans a.a.symm,c.pos.trans a.pos.symm,by
    intro z hz
    change a.a.symm (c.a z) = z
    rw [c.fixes z hz, a.a.symm_apply_eq]
    exact (a.fixes z hz).symm⟩
  have comm (z : S) : m.a (G.f z) = G.f (b.a z) := a.a.symm_apply_eq.mpr (sq z)
  refine ⟨m.deck F,b.deck F,m.over F,b.over F,intertwine F graph m b comm,?_⟩
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S F.P) x
  have e : m.a.trans a.a = c.a := by
    ext z
    exact a.a.apply_symm_apply _
  change TeichmullerSpace.mk (MarkingTransport.rebase m.a m.pos.pull F.P
      (MarkingTransport.rebase a.a a.pos.pull F.P M)) =
    TeichmullerSpace.mk (MarkingTransport.rebase c.a c.pos.pull F.P M)
  have h : ∀ (r : S ≃ₜ S) (p : Positive r), r = c.a →
      TeichmullerSpace.mk (MarkingTransport.rebase r p.pull F.P M) =
      TeichmullerSpace.mk (MarkingTransport.rebase c.a c.pos.pull F.P M) := by
    rintro r p rfl
    rfl
  exact h _ (m.pos.trans a.pos) e

end DouadyHubbard
