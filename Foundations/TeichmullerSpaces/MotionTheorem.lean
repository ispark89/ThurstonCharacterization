/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.ContinuousLift
public import Foundations.TeichmullerSpaces.CountFiber
public import Foundations.TeichmullerSpaces.LabelCover
public import Foundations.TeichmullerSpaces.MovingLabels
public import Foundations.TeichmullerSpaces.MotionForward
public import Foundations.TeichmullerSpaces.MotionBackward

@[expose] public section
open Teichmuller.Deformation
/-! # Continuity and holomorphicity for the marked quotient -/
open Surface Thurston Thurston.Sphere Filter Topology
open scoped Manifold ContDiff Thurston.Sphere unitInterval
namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Set Function in
open scoped OnePoint in
/-- Move all the marks in one affine patch, using a pole away from
the base configuration. Along a sufficiently short path the tent motion
and the original marking have identical label tracks. Relative isotopy
identifies their endpoints. This uses only the QC topology. -/
theorem continuous_marking_of_beltrami {D : Type} [TopologicalSpace D] [LocallyPathConnectedSpace D]
    (F : ThurstonMap S) (t : D) (a : D → SphereMarking S)
    (h : ∀ᶠ w in 𝓝 t, ∀ x : S, ContinuousAt (fun p : D × S => (a p.1).val p.2) (w,x)) :
    letI := teichMetric F
    ContinuousAt (markedPoint F ∘ a) t := by
  let := teichMetric F
  let : Fintype ↥F.P := F.pcf.fintype
  obtain ⟨z,hz⟩ := (F.pcf.image (a t).val).exists_notMem
  obtain ⟨r,dr,rz⟩ := send_to_infty z
  let b (w : D) : S ≃ₜ Y := (a w).val.trans r
  let A : SphereQuadratic.Frame S := ⟨b t,positive_of_biholomorph ((a t).property.marked F.P)
    r dr (inverse_holomorphic dr)⟩
  let v (w : D) (i : F.P) := south (b w i)
  let p := v t
  let d (w : D) := v w - p
  have dz : d t = 0 := sub_self _
  have safe (i : F.P) : b t i ∈ south.source := by
    rw [south_source]
    exact fun e => hz ⟨i,i.property,r.injective (e.trans rz.symm)⟩
  have cp (i : F.P) : (p i : Y) = b t i := south.left_inv (safe i)
  have inj : Injective p := by
    intro i j e
    exact Subtype.ext ((b t).injective (by rw [← cp,← cp,e]))
  obtain ⟨R,hr,sep⟩ := Tent.radius inj
  have joint : ∀ᶠ w in 𝓝 t, ∀ x : S,
      ContinuousAt (fun u : D × S => b u.1 u.2) (w,x) :=
    h.mono fun w hw x => r.continuous.continuousAt.comp (hw x)
  have labels : ∀ᶠ w in 𝓝 t, ∀ i : F.P, ContinuousAt (fun u => b u i) w := by
    filter_upwards [joint] with w hw i
    exact (hw i).comp (f := fun u : D => (u,(i:S))) (x := w)
      (continuous_id.prodMk continuous_const).continuousAt
  have patch : ∀ᶠ w in 𝓝 t, ∀ i : F.P, b w i ∈ south.source :=
    eventually_all.mpr fun i =>
      (labels.self_of_nhds i).eventually (south.open_source.eventually_mem (safe i))
  have cd : ∀ᶠ w in 𝓝 t, ContinuousAt d w := by
    filter_upwards [labels,patch] with w hw hw'
    have cv : ContinuousAt v w := continuousAt_pi.mpr fun i =>
      (south.continuousAt (hw' i)).comp (f := fun u => b u i) (x := w) (hw i)
    exact cv.sub continuousAt_const
  have sm := (Tent.cont_size.continuousAt.comp cd.self_of_nhds).eventually
    (gt_mem_nhds (show Tent.size (d t) < R by simpa [dz,Tent.size] using hr))
  let V := {w | (∀ x : S, ContinuousAt (fun u : D × S => b u.1 u.2) (w,x)) ∧
    (∀ i : F.P, b w i ∈ south.source) ∧ ContinuousAt d w ∧ Tent.size (d w) < R}
  have hv : V ∈ 𝓝 t := joint.and (patch.and (cd.and sm))
  have ct : ContinuousAt (Teichmuller.Deformation.displacedPoint F.P A p R) 0 :=
    Teichmuller.Deformation.displaced_continuous F.pcf A p hr (Teichmuller.Deformation.projection_of_small_distortion F.pcf
      Teichmuller.Deformation.small_distortion A)
  have c : ContinuousAt (Teichmuller.Deformation.displacedPoint F.P A p R ∘ d) t :=
    ContinuousAt.comp (by rw [dz]; exact ct) cd.self_of_nhds
  apply c.congr_of_eventuallyEq
  filter_upwards [pathComponentIn_mem_nhds hv] with w hw
  obtain ⟨q,hq⟩ := hw
  let u (s : I) := b (q s)
  let l (s : I) := d (q s)
  let k (s : I) := A.a.trans (Tent.maps p R (l s))
  have cu : Continuous (fun x : I × S => u x.1 x.2) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((hq x.1).1 x.2).comp (f := fun y : I × S => (q y.1,y.2)) (x := x)
      ((q.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
  have cl : Continuous l := continuous_iff_continuousAt.mpr fun s =>
    (hq s).2.2.1.comp (f := fun t => q t) (x := s) q.continuous.continuousAt
  have ck : Continuous (fun x : I × S => k x.1 x.2) :=
    (Tent.joint p (R := R) (d := l) cl (fun s => (hq s).2.2.2)).comp
      (f := fun z : I × S => (z.1,A.a z.2)) (continuous_fst.prodMk (A.a.continuous.comp continuous_snd))
  have start : u 0 = k 0 := by unfold u k l; rw [q.source,dz,Tent.zero]; rfl
  have agree (s : I) (x : S) (hx : x ∈ F.P) : u s x = k s x := by
    let i : F.P := ⟨x,hx⟩
    change b (q s) i = Tent.maps p R (d (q s)) (b t i)
    rw [← cp,Tent.place sep (hq s).2.2.2 i]
    rw [show p i + d (q s) i = v (q s) i by simp [d]]
    exact (south.left_inv ((hq s).2.1 i)).symm
  have iso := Tent.relative_path start cu ck agree
  unfold u k l at iso
  rw [q.target] at iso
  exact TeichmullerSpace.mk_eq_mk.mpr ⟨r,dr,inverse_holomorphic dr,iso⟩

/-- Joint continuity in a locally path connected parameter space suffices.
This is the continuity of markings needed for the motion criterion,
proved directly by the Beltrami and tent argument rather than the full
compact-open quotient assertion. -/
theorem continuous_marking {D : Type} [TopologicalSpace D] [LocallyPathConnectedSpace D]
    (F : ThurstonMap S) (t : D) (a : D → SphereMarking S)
    (h : ∀ᶠ w in 𝓝 t, ∀ x : S, ContinuousAt (fun p : D × S => (a p.1).val p.2) (w,x)) :
    letI := teichMetric F
    ContinuousAt (markedPoint F ∘ a) t :=
  continuous_marking_of_beltrami F t a h

/-- Closed coincidence follows from the direct marking-continuity theorem. -/
theorem Motion.coincidence (F : ThurstonMap S) {a : I → SphereMarking S}
    (c : Continuous (fun p : I × S => (a p.1).val p.2))
    {b : I → TeichmullerSpace S F.P} (cb : letI := teichMetric F; Continuous b) :
    IsClosed {t | markedPoint F (a t) = b t} := by
  let := teichMetric F
  let : LocallyPathConnectedSpace I := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  exact isClosed_eq (continuous_iff_continuousAt.mpr fun t =>
    continuous_marking F t a (Eventually.of_forall fun _ _ => c.continuousAt)) cb

omit [CompactSpace S] in
/-- Local description of the complex structure of the marked sphere.
A holomorphic family has a local holomorphic motion of representatives,
and such motions give holomorphic families. This is the local section
and projection property of the marked configuration space. -/
theorem External.sphere_motion_iff (_compact : CompactSpace S) [FiniteDimensional ℂ E]
    (F : ThurstonMap S) (t : E)
    (u : E → TeichmullerSpace S F.P) :
    letI := teichMetric F
    letI := teichAtlas F
    (∀ᶠ z in 𝓝 t, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, LabelSpace F) u z) ↔
      ∃ a : E → SphereMarking S, SphereMotionAt t a ∧ u =ᶠ[𝓝 t] markedPoint F ∘ a := by
  let := _compact
  let := NormedSpace.restrictScalars ℝ ℂ E
  exact ⟨motion_forward F t u (continuous_marking F t), motion_backward F t u (continuous_marking F)⟩

end Surface
