/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.MarkedActions
@[expose] public section
open Surface Thurston Set Function Filter Topology
noncomputable section
namespace Surface
open Intermediate

/-- Local injectivity suffices when isometries act transitively on each
fiber. One injectivity radius works simultaneously at all points of a
fiber. Balls of half that radius give disjoint sheets of a trivialization. -/
theorem Intermediate.cover_of_transitive {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    {p : X → Y} (hq : IsQuotientMap p) (tr : TransitiveOver p)
    (inj : ∀ x, ∃ U ∈ 𝓝 x, InjOn p U) : IsCoveringMap p := by
  classical
  have po : IsOpenMap p := by
    intro U ho
    apply hq.isCoinducing.isOpen_preimage.mp
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨y,hy,he⟩
    obtain ⟨a,ha,rfl⟩ := tr y x he
    refine ⟨a '' U, ?_, a.toHomeomorph.isOpenMap U ho, mem_image_of_mem a hy⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz,(ha z).symm⟩
  intro y
  obtain ⟨x,rfl⟩ := hq.surjective y
  obtain ⟨U,hu,ui⟩ := inj x
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp hu
  let I := ↥(p ⁻¹' {p x})
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have : Nonempty I := ⟨⟨x,rfl⟩⟩
  have : Nonempty (Y → X) := ⟨fun _ => x⟩
  let V (i : I) := Metric.ball i.val (d/2)
  let W := p '' Metric.ball x (d/2)
  have wi (i : I) : InjOn p (Metric.ball i.val d) := by
    obtain ⟨a,ha,ax⟩ := tr i.val x i.property
    have inside (t : X) (ht : t ∈ Metric.ball i.val d) : a t ∈ U :=
      sub (Metric.mem_ball.mpr (by rw [← ax,a.dist_eq];exact ht))
    intro z hz w hw e
    exact a.injective (ui (inside z hz) (inside w hw) ((ha z).trans (e.trans (ha w).symm)))
  have single (i : I) : InjOn p (V i) := (wi i).mono (Metric.ball_subset_ball (by linarith))
  have dis : Pairwise (Function.onFun Disjoint V) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi hj
    have h₁ : dist z i.val < d/2 := hi
    have h₂ : dist z j.val < d/2 := hj
    have near : i.val ∈ Metric.ball j.val d := Metric.mem_ball.mpr (by
      linarith [dist_triangle i.val z j.val,dist_comm z i.val])
    exact ne (Subtype.ext (wi j near (Metric.mem_ball_self hd)
      ((show p i.val = p x from i.property).trans (show p j.val = p x from j.property).symm)))
  have sur (i : I) : SurjOn p (V i) W := by
    obtain ⟨a,ha,ax⟩ := tr x i.val (show p i.val = p x from i.property).symm
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨a z,Metric.mem_ball.mpr (by rw [← ax,a.dist_eq];exact hz),ha z⟩
  have onto : p ⁻¹' W ⊆ ⋃ i, V i := by
    rintro z ⟨t,ht,eq⟩
    obtain ⟨a,ha,rfl⟩ := tr t z eq
    exact mem_iUnion.mpr ⟨⟨a x,ha x⟩,Metric.mem_ball.mpr (by rw [a.dist_eq];exact ht)⟩
  have oi (i : I) {O : Set Y} (hs : O ⊆ W) :
      IsOpen O ↔ IsOpen (p ⁻¹' O ∩ V i) := by
    refine ⟨fun h => (h.preimage hq.continuous).inter Metric.isOpen_ball, fun h => ?_⟩
    have e : p '' (p ⁻¹' O ∩ V i) = O := by
      ext w
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact hz.1
      · intro hw
        obtain ⟨z,hz,rfl⟩ := sur i (hs hw)
        exact ⟨z,⟨hw,hz⟩,rfl⟩
    exact e ▸ po _ h
  let t := IsOpen.trivializationDiscrete V W (po _ Metric.isOpen_ball) oi single sur dis onto
  have h : p x ∈ t.baseSet := by
    simp only [t,IsOpen.trivializationDiscrete_baseSet]
    exact mem_image_of_mem p (Metric.mem_ball_self (half_pos hd))
  exact (IsEvenlyCovered.of_trivialization h).to_isEvenlyCovered_preimage

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] (F : ThurstonMap S)

local instance metricEvenly : MetricSpace (TeichmullerSpace S F.P) := teichMetric F
local instance topologyEvenly : TopologicalSpace (Moduli F) := moduliTopology F

/-- Construct the covering using local injectivity and the isometric
changes of marking in each fiber. -/
theorem projection_cover
    (tr : ∀ x y, proj F x = proj F y → ∃ a : PureMark F.P, a.act x = y)
    (inj : ∀ x, ∃ U ∈ 𝓝 x, InjOn (proj F) U) : IsCoveringMap (proj F) := by
  refine Intermediate.cover_of_transitive ⟨⟨rfl⟩, projection_onto F⟩ ?_ inj
  intro x y eq
  obtain ⟨a,ha⟩ := tr x y eq
  exact ⟨a.deck F,a.over F,ha⟩

end Surface
end
