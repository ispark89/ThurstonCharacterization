/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.MotionTheorem
public import Foundations.Quasiconformal.Beltrami.BeltramiQuotHomeo

@[expose] public section
/-! # The compact-open marking projection: what is needed in DH

Continuous local sections give the open-set reflection of the projection.
Continuity for locally path connected families is already proved directly
in MotionTheorem. The full compact-open quotient theorem would follow
from local path connectedness of the marking space, which is not assumed.
-/
open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Surface
namespace Tent
private theorem local_joint {ι E S : Type} [Fintype ι] [TopologicalSpace E] [TopologicalSpace S]
    (p : ι → ℂ) (m : S ≃ₜ Y) {d : E → ι → ℂ} {R : ℝ} {t : E}
    (cd : ∀ᶠ z in 𝓝 t, ContinuousAt d z) (sm : ∀ᶠ z in 𝓝 t, size (d z) < R) :
    ∀ᶠ z in 𝓝 t, ∀ x : S,
      ContinuousAt (fun w : E × S => maps p R (d w.1) (m w.2)) (z,x) := by
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (cd.and sm)
  have cu : ContinuousOn d U := fun z hz => (sub hz).1.continuousWithinAt
  have hu := joint p (R := R) (continuousOn_iff_continuous_domRestrict.mp cu)
    (fun z => (sub z.property).2)
  let V := (Prod.fst : E × S → E) ⁻¹' U
  have cont : ContinuousOn (fun w : E × S => maps p R (d w.1) (m w.2)) V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let f : V → U := fun w => ⟨w.val.1,w.property⟩
    have cf : Continuous f := (continuous_fst.comp continuous_subtypeVal).subtype_mk _
    exact hu.comp (cf.prodMk (m.continuous.comp (continuous_snd.comp continuous_subtypeVal)))
  filter_upwards [op.eventually_mem mem] with z hz
  exact fun x => cont.continuousAt ((op.preimage continuous_fst).mem_nhds (x := (z,x)) hz)

end Tent

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S] [CompactSpace S] in
/-- Joint continuity near the parameter implies compact-open continuity. -/
theorem continuous_into_marking {D : Type} [TopologicalSpace D]
    (t : D) (a : D → SphereMarking S)
    (h : ∀ᶠ w in 𝓝 t, ∀ x : S, ContinuousAt (fun p : D × S => (a p.1).val p.2) (w,x)) :
    letI := markingTopology S
    ContinuousAt a t := by
  let := markingTopology S
  apply (Topology.IsInducing.induced
    (fun b : SphereMarking S => b.val.toContinuousMap)).continuousAt_iff.mpr
  let U := {w : D | ∀ x : S, ContinuousAt (fun p : D × S => (a p.1).val p.2) (w,x)}
  have hc : ContinuousOn (fun w => (a w).val.toContinuousMap) U := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    intro p hp
    exact (hp.1 p.2).continuousWithinAt
  exact hc.continuousAt h

/-- The marking projection has compact-open continuous local sections. -/
theorem marking_local_sections (F : ThurstonMap S) :
    letI := teichMetric F
    letI := markingTopology S
    ∀ y : TeichmullerSpace S F.P, ∃ g : TeichmullerSpace S F.P → SphereMarking S,
      ContinuousAt g y ∧ ∀ᶠ z in 𝓝 y, markedPoint F (g z) = z := by
  let := teichMetric F
  let := markingTopology S
  let := teichAtlas F
  let := teichAnalytic F
  let : IsManifold 𝓘(ℂ, LabelSpace F) 1 (TeichmullerSpace S F.P) :=
    IsManifold.of_le (n := ω) le_top
  apply Beltrami.localSections_of_chartLifts (markedPoint F) (LabelSpace F)
  intro y
  let c := chartAt (LabelSpace F) y
  have src : y ∈ c.source := mem_chart_source _ _
  have dc := mdifferentiable_chart (I := 𝓘(ℂ, LabelSpace F)) y
  have inv : ∀ᶠ z in 𝓝 (c y),
      MDifferentiableAt 𝓘(ℂ, LabelSpace F) 𝓘(ℂ, LabelSpace F) c.symm z :=
    (c.open_target.eventually_mem (c.map_source src)).mono fun _ h => dc.mdifferentiableAt_symm h
  obtain ⟨a,_,eq,n,p,R,d,hr,dt,dd,ea⟩ :=
    tent_motion_forward F (c y) c.symm (continuous_marking F _) inv
  have small : ∀ᶠ z in 𝓝 (c y), Tent.size (d z) < R :=
    (Tent.cont_size.continuousAt.comp dd.self_of_nhds.continuousAt).eventually
      (gt_mem_nhds (show Tent.size (d (c y)) < R by simpa [dt,Tent.size] using hr))
  have joint := Tent.local_joint p (a (c y)).val (dd.mono fun _ h => h.continuousAt) small
  have ja : ∀ᶠ z in 𝓝 (c y), ∀ x : S,
      ContinuousAt (fun w : LabelSpace F × S => (a w.1).val w.2) (z,x) := by
    have e : (fun w : LabelSpace F × S => (a w.1).val w.2) =
        (fun w => Tent.maps p R (d w.1) ((a (c y)).val w.2)) := by
      funext w
      rw [ea w.1]
      rfl
    rw [e]
    exact joint
  exact ⟨a,continuous_into_marking _ _ ja,eq.symm⟩

/-- One direction of the full quotient-topology assertion is unconditional:
any set with compact-open open preimage is metric-open. -/
theorem marking_reflects_open (F : ThurstonMap S) :
    letI := teichMetric F
    letI := markingTopology S
    ∀ U : Set (TeichmullerSpace S F.P), IsOpen (markedPoint F ⁻¹' U) → IsOpen U := by
  let := teichMetric F
  let := markingTopology S
  intro U h
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨g,hg,he⟩ := marking_local_sections F y
  have hm : g y ∈ markedPoint F ⁻¹' U := by
    change markedPoint F (g y) ∈ U
    rwa [he.self_of_nhds]
  have hpre : ∀ᶠ z in 𝓝 y, markedPoint F (g z) ∈ U := hg.preimage_mem_nhds (h.mem_nhds hm)
  exact (hpre.and he).mono fun z hz => hz.2 ▸ hz.1

/-- The remaining topological issue for the full compact-open quotient
theorem is local path connectedness of the positive homeomorphism space.
This theorem makes that additional hypothesis explicit. -/
theorem marking_quotient_of_locally_path_connected (F : ThurstonMap S) :
    letI := teichMetric F
    letI := markingTopology S
    LocallyPathConnectedSpace (SphereMarking S) → IsQuotientMap (markedPoint F) := by
  let := teichMetric F
  let := markingTopology S
  intro h
  let := h
  apply Beltrami.quotient_of_lifts (markedPoint F) _ (marking_local_sections F)
  apply continuous_iff_continuousAt.mpr
  intro t
  have cj : Continuous (fun p : SphereMarking S × S => p.1.val p.2) := by
    have cm : Continuous (fun a : SphereMarking S => a.val.toContinuousMap) :=
      continuous_induced_dom
    exact (cm.comp continuous_fst).eval continuous_snd
  exact continuous_marking F t id (Eventually.of_forall fun _ _ => cj.continuousAt)

end Surface
end
