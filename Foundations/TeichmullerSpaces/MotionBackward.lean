/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.ChartMotion
public import Foundations.TeichmullerSpaces.JointMotion

@[expose] public section
/-! # From a sphere motion to a holomorphic family of Teichmüller points -/
open Surface Thurston Thurston.Sphere Filter Topology
open scoped Manifold Thurston.Sphere ContDiff
noncomputable section
namespace Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A pointwise holomorphic motion defines a holomorphic family. Joint
continuity and continuity of the marking projection supply the single
chart in which the cross-ratio derivatives are computed. -/
theorem motion_backward (F : ThurstonMap S) (t : E) (u : E → TeichmullerSpace S F.P) :
    letI := teichMetric F
    letI := teichAtlas F
    (∀ (z : E) (a : E → SphereMarking S), (∀ᶠ w in 𝓝 z, ∀ x : S,
      ContinuousAt (fun p : E × S => (a p.1).val p.2) (w,x)) → ContinuousAt (markedPoint F ∘ a) z) →
    (∃ a : E → SphereMarking S, SphereMotionAt t a ∧ u =ᶠ[𝓝 t] markedPoint F ∘ a) →
    ∀ᶠ z in 𝓝 t, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ, LabelSpace F) u z := by
  let := teichMetric F
  let := teichAtlas F
  let := teichAnalytic F
  let : IsManifold 𝓘(ℂ, LabelSpace F) 1 (TeichmullerSpace S F.P) :=
    IsManifold.of_le (n := ω) le_top
  rintro continuousMark ⟨a,ha,eq⟩
  by_cases hp : 3 ≤ F.P.ncard
  case neg =>
    let := three_points_rigid F (by omega)
    have same : u = fun _ => u t := funext fun _ => Subsingleton.elim _ _
    rw [same]
    exact Eventually.of_forall fun _ => mdifferentiableAt_const
  let v := markedPoint F ∘ a
  unfold SphereMotionAt at ha
  filter_upwards [eq.eventuallyEq_nhds,ha.eventually_nhds] with z hz h
  have cv : ContinuousAt v z := continuousMark z a
    (h.eventually_nhds.mono fun _ k => Motion.joint_sphere (a := fun s => (a s).val) k)
  let e := chartAt (LabelSpace F) (v z)
  have src : v z ∈ e.source := mem_chart_source _ _
  have dv : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ, LabelSpace F) (e ∘ v) z :=
    mdifferentiableAt_iff_differentiableAt.mpr
      (differentiableAt_pi.mpr (chart_motion F hp a (v z) src cv h.self_of_nhds))
  have de := (mdifferentiable_chart (I := 𝓘(ℂ, LabelSpace F)) (v z)).mdifferentiableAt_symm
    (e.map_source src)
  apply (de.comp z dv).congr_of_eventuallyEq
  filter_upwards [hz,cv.eventually (e.open_source.eventually_mem src)] with w hw hs
  exact hw.trans (e.left_inv hs).symm

end Surface
end
