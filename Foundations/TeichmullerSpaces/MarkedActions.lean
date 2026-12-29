/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Geometry
public import Foundations.TeichmullerSpaces.Intermediate
public import Foundations.RiemannSurfaces.Ramification

@[expose] public section
/-! # Pure changes of marking

A common change of marking preserves each admissible dilatation, by
precomposition of the relative isotopy. This gives an isometry over
labelled moduli. We also record the action on the cylinder tests. -/
open Surface Thurston Set Function Filter Topology
open scoped Manifold Thurston.Sphere
noncomputable section
open scoped OnePoint
namespace Surface
variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

structure PureMark (P : Set S) where
  a : S ≃ₜ S
  pos : Positive a
  fixes : ∀ x ∈ P, a x = x

end Surface

namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]

namespace PureMark

variable {P : Set S} (a : PureMark P)

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [CompactSpace S] [OrientedSurface S] in
theorem maps : MapsTo a.a P P := by
  intro z hz
  rwa [a.fixes z hz]

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [CompactSpace S] [OrientedSurface S] in
theorem inverse_maps : MapsTo a.a.symm P P := by
  intro z hz
  rwa [a.a.symm_apply_eq.mpr (a.fixes z hz).symm]

def act : TeichmullerSpace S P ≃ TeichmullerSpace S P :=
  MarkingTransport.equiv a.a a.pos.pull a.pos.symm.pull a.maps a.inverse_maps

end PureMark
end Surface

namespace Surface.Labels
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

section Transport
variable (a : PureMark P)

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S] in
theorem fixes_set : a.a '' P = P := by
  have eq : EqOn a.a id P := fun _ h => a.fixes _ h
  rw [eq.image_eq,Set.image_id]

def inverse : PureMark P :=
  ⟨a.a.symm,a.pos.symm,fun p hp => a.a.symm_apply_eq.mpr (a.fixes p hp).symm⟩

theorem cylinder_rebase {M : MarkedRiemannSurface S P} {C : Set S} {b : Bool} {h : ℝ}
    (test : RepresentsCylinder M C b h) :
    RepresentsCylinder (MarkingTransport.rebase a.a a.pos.pull P M) (a.a.symm '' C) b h := by
  let := M.topology
  let := M.charted
  obtain ⟨pos,u,hol,av,per,inj,core,emb⟩ := test
  refine ⟨pos,u,hol,?_,per,inj,?_,emb⟩
  · rintro z hz ⟨p,hp,e⟩
    exact av z hz ⟨a.a p,a.maps hp,e⟩
  · have same := core.image a.a.symm (fixes_set (inverse a))
    rw [← Set.range_comp] at same
    exact same

theorem change_height (x : TeichmullerSpace S P) (C : Set S) (b : Bool) :
    cylinderHeight (a.act x) (a.a.symm '' C) b = cylinderHeight x C b := by
  unfold cylinderHeight
  congr 1
  ext h
  constructor
  · rintro ⟨M,hm,rep⟩
    refine ⟨MarkingTransport.rebase a.a.symm a.pos.symm.pull P M,
      a.act.symm_apply_eq.mpr hm,?_⟩
    have u := cylinder_rebase (inverse a) rep
    rwa [show (inverse a).a.symm = a.a from rfl,a.a.image_symm,Set.image_preimage_eq _ a.a.surjective] at u
  · rintro ⟨M,rfl,rep⟩
    exact ⟨_,rfl,cylinder_rebase a rep⟩

theorem change_length (x : TeichmullerSpace S P) (C : Set S) :
    geodesicLength (a.act x) C = geodesicLength x (a.a '' C) := by
  have eq := change_height a x (a.a '' C) false
  rw [a.a.image_symm,Set.preimage_image_eq _ a.a.injective] at eq
  rw [geodesicLength,geodesicLength,eq]
end Transport
end Surface.Labels

namespace Surface
open Labels
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  (F : ThurstonMap S)

local instance metricMonodromy : MetricSpace (TeichmullerSpace S F.P) := teichMetric F

namespace PureMark
variable (a : PureMark F.P)

omit [CompactSpace S] in
theorem «over» (x : TeichmullerSpace S F.P) : proj F (a.act x) = proj F x := by
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S F.P) x
  let N := MarkingTransport.rebase a.a a.pos.pull F.P M
  let := M.topology
  let := M.charted
  let := N.topology
  let := N.charted
  exact Quot.sound (r := SameLabels F) (a := TeichmullerSpace.mk N) (b := TeichmullerSpace.mk M)
    ⟨N,M,rfl,rfl,Homeomorph.refl M.X,mdifferentiable_id,mdifferentiable_id,
      fun z hz => congrArg M.f (a.fixes z hz)⟩

omit [CompactSpace S] in
private theorem dist_act_le (x y : TeichmullerSpace S F.P) :
    dist (a.act x) (a.act y) ≤ dist x y := by
  let := F.sphere.some.symm.compactSpace
  rw [teichMetric_dist F, teichMetric_dist F, ← Surface.FiniteType.distance_sphere F.sphere,
    ← Surface.FiniteType.distance_sphere F.sphere]
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S F.P) x
  obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S F.P) y
  let := M.topology
  let := M.charted
  let := N.topology
  let := N.charted
  let U := MarkingTransport.rebase a.a a.pos.pull F.P M
  let V := MarkingTransport.rebase a.a a.pos.pull F.P N
  obtain ⟨g,qc,_,iso⟩ := (External.teich_extremal F.pcf (Or.inl F.sphere) M N _).2 le_rfl
  have bd := (External.teich_extremal F.pcf (Or.inl F.sphere) U V _).1 g qc (iso.precomposeHomeo a.a a.maps)
  exact le_of_mul_le_mul_left (Real.exp_le_exp.mp bd) (by norm_num : (0 : ℝ) < 2)

omit [CompactSpace S] in
theorem isometric : Isometry a.act := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  refine le_antisymm (dist_act_le F a x y) ?_
  have bd := dist_act_le F (Labels.inverse a) (a.act x) (a.act y)
  change dist (a.act.symm (a.act x)) (a.act.symm (a.act y)) ≤ _ at bd
  rwa [a.act.symm_apply_apply,a.act.symm_apply_apply] at bd

def deck : TeichmullerSpace S F.P ≃ᵢ TeichmullerSpace S F.P :=
  ⟨a.act, isometric F a⟩

end PureMark

omit [CompactSpace S] in
theorem projection_onto : Surjective (proj F) := fun y => Quot.exists_rep y

end Surface
end
