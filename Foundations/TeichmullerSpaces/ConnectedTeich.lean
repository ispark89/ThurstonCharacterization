/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.MotionTheorem

@[expose] public section
/-! # Connectedness of the marked sphere's Teichmüller space

An isotopy fixing infinity stays positive, as can be tested using
displacements entirely in the finite chart. The continuity theorem for
jointly continuous families of positive markings then gives a path
in Teichmüller space between any two marked spheres.
-/
open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Thurston.Sphere OnePoint Manifold unitInterval
noncomputable section
namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace Plane S] [OrientedSurface S] {c : S}

namespace LabelPaths.Track

theorem positive (A : Track c) (base : PositiveMarking (A.a 0)) (t : I) :
    PositiveMarking (A.a t) := by
  let x := (A.a t).symm ((0:ℂ):Y)
  have ex : A.a t x = ((0:ℂ):Y) := (A.a t).apply_symm_apply _
  have hx : x ≠ c := by
    intro e
    rw [e,A.pin] at ex
    exact OnePoint.coe_ne_infty _ ex.symm
  apply Orientation.propagate _ x ex
  have h : Orientation.test (south ∘ A.a 0) x :=
    (orientedChart_iff _).mp base _ (chart_mem_atlas Plane x) _ (mem_chart_source _ _)
      ⟨trivial,A.avoid 0 hx⟩
  apply SameOrientation.trans h
  let U := ({c} : Set S)ᶜ
  let D := U \ {x}
  let T : I × ↥D → I := fun z => z.1 * t
  have ct : Continuous T := continuous_fst.mul continuous_const
  have cy : Continuous (fun z : I × ↥D => south (A.a (T z) z.2)) :=
    south.continuousOn.comp_continuous
      (A.joint.comp (ct.prodMk (continuous_subtypeVal.comp continuous_snd)))
      (fun z => A.avoid _ z.2.property.1)
  let H : C(I × ↥D, ℂ) := ⟨fun z => south (A.a (T z) z.2) - south (A.a (T z) x),
    cy.sub ((A.cont_label hx).comp ct)⟩
  apply SameOrientation.of_homotopy isClosed_singleton.isOpen_compl (show x ∈ U from hx) H
  · intro s y
    exact sub_ne_zero.mpr (fun e => y.property.2 ((A.a (s*t)).injective
      (south.injOn (A.avoid _ y.property.1) (A.avoid _ hx) e)))
  · intro y; simp [H,T]
  · intro y; simp [H,T]

variable [ConnectedSpace S] [CompactSpace S]

theorem continuous_marked (A : Track c) (base : PositiveMarking (A.a 0)) (F : ThurstonMap S) :
    letI := teichMetric F
    Continuous (fun u : I => TeichmullerSpace.mk ((A.positive base u).marked F.P)) := by
  let := teichMetric F
  let : LocallyPathConnectedSpace I := (convex_Icc (𝕜:=ℝ) _ _).locallyPathConnectedSpace
  let a : I → SphereMarking S := fun u => ⟨A.a u,A.positive base u⟩
  exact continuous_iff_continuousAt.mpr (fun t =>
    continuous_marking F t a (Eventually.of_forall fun _ _ => A.joint.continuousAt))

end LabelPaths.Track

open LabelPaths
variable [ConnectedSpace S] [CompactSpace S]

theorem teich_preconnected (F : ThurstonMap S) :
    letI := teichMetric F
    PreconnectedSpace (TeichmullerSpace S F.P) := by
  let := teichMetric F
  obtain ⟨a,ha⟩ := External.positive_marking inferInstance F.sphere
  let : ConnectedSpace (TeichmullerSpace S F.P) := Beltrami.sphere_connected F.pcf ⟨a,ha⟩
  infer_instance

end Surface
end
