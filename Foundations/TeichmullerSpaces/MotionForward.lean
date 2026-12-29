/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Isotopy.Tent
public import Foundations.TeichmullerSpaces.MotionBasics

@[expose] public section
/-! # Local holomorphic motions realizing families of Teichmüller points

In a normalized chart, move the free labels with compactly supported
tent functions. The three normalizing labels stay fixed. Continuity of
the marking projection locates the resulting family in the same chart. -/
open Surface Thurston Thurston.Sphere Set Function Filter Topology
open scoped Manifold Thurston.Sphere OnePoint ContDiff
noncomputable section
namespace Surface
namespace Tent

private theorem normal_radius {ι : Type} [Fintype ι] {p : ι → ℂ} (inj : Injective p)
    (zero : ∀ i, p i ≠ 0) (one : ∀ i, p i ≠ 1) :
    ∃ R : ℝ, 0 < R ∧ (∀ i j, i ≠ j → R ≤ dist (p i) (p j)) ∧
      ((0 : ℂ) : Y) ∈ outside p R ∧ ((1 : ℂ) : Y) ∈ outside p R := by
  obtain ⟨r,hr,sep⟩ := radius inj
  have h : ∀ᶠ R in 𝓝 (0 : ℝ), ∀ i, R < dist 0 (p i) ∧ R < dist 1 (p i) := by
    refine eventually_all.mpr fun i => ?_
    exact Eventually.and (gt_mem_nhds (dist_pos.mpr (zero i).symm))
      (gt_mem_nhds (dist_pos.mpr (one i).symm))
  have pos : ∀ᶠ R in 𝓝[>] (0 : ℝ), 0 < R := self_mem_nhdsWithin
  have lt : ∀ᶠ R in 𝓝 (0 : ℝ), R < r := gt_mem_nhds hr
  obtain ⟨R,hR,lo,ev⟩ := (pos.and ((lt.and h).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨R,hR,fun i j ne => lo.le.trans (sep _ _ ne),?_,?_⟩
  · rintro ⟨w,hw,eq⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    rw [OnePoint.coe_injective eq] at hi
    exact (ev i).1.not_ge (Metric.mem_closedBall.mp hi)
  · rintro ⟨w,hw,eq⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    rw [OnePoint.coe_injective eq] at hi
    exact (ev i).2.not_ge (Metric.mem_closedBall.mp hi)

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
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A finite-dimensional family of tent perturbations of a fixed marking. -/
def Tent.Germ (t : E) (a : E → SphereMarking S) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℂ) (R : ℝ) (d : E → Fin n → ℂ),
    0 < R ∧ d t = 0 ∧ (∀ᶠ z in 𝓝 t, DifferentiableAt ℂ d z) ∧
    ∀ z, (a z).val = (a t).val.trans (Tent.maps p R (d z))

/-- The forward implication of the motion criterion requires only
continuity of the projection on jointly continuous families. -/
theorem tent_motion_forward (F : ThurstonMap S) (t : E) (u : E → TeichmullerSpace S F.P) :
    letI := teichMetric F
    letI := teichAtlas F
    (∀ (a : E → SphereMarking S), (∀ᶠ z in 𝓝 t, ∀ x : S,
      ContinuousAt (fun p : E × S => (a p.1).val p.2) (z,x)) → ContinuousAt (markedPoint F ∘ a) t) →
    (∀ᶠ z in 𝓝 t, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ, LabelSpace F) u z) →
    ∃ a : E → SphereMarking S, SphereMotionAt t a ∧ u =ᶠ[𝓝 t] markedPoint F ∘ a ∧ Tent.Germ t a := by
  let := teichMetric F
  let := teichAtlas F
  let := teichAnalytic F
  let : IsManifold 𝓘(ℂ, LabelSpace F) 1 (TeichmullerSpace S F.P) :=
    IsManifold.of_le (n := ω) le_top
  intro continuousMark hu
  by_cases hp : 3 ≤ F.P.ncard
  case neg =>
    let := three_points_rigid F (by omega)
    obtain ⟨m,hm,_⟩ := sphere_representative F (u t)
    refine ⟨fun _ => ⟨m,hm⟩,Eventually.of_forall fun _ _ => mdifferentiableAt_const,
      Eventually.of_forall fun _ => Subsingleton.elim _ _,0,0,1,fun _ => 0,one_pos,rfl,
      Eventually.of_forall fun _ => differentiableAt_const _,?_⟩
    intro z
    rw [Tent.zero]
    rfl
  obtain ⟨x,y,c,l,xy,yc,xc,rest,repr⟩ := normalized_charts F hp
  let e := chartAt (LabelSpace F) (u t)
  have src : u t ∈ e.source := mem_chart_source _ _
  obtain ⟨m,hm,base,ma,mb,mc,ml⟩ := repr (u t) (u t) src
  let p := e (u t)
  have inj := m.injective.comp (Subtype.val_injective (p := (· ∈ F.P)))
  have good (i) : l i ∉ ({x,y,c} : Set F.P) :=
    show l i ∈ ({x,y,c} : Set F.P)ᶜ from rest ▸ mem_range_self i
  have one (i) : p i ≠ 1 := fun a => good i (by
    rw [show l i = y from inj ((ml i).trans ((congrArg OnePoint.some a).trans mb.symm))]
    simp)
  have zero (i) : p i ≠ 0 := fun a => good i (by
    rw [show l i = x from inj ((ml i).trans ((congrArg OnePoint.some a).trans ma.symm))]
    simp)
  have neq : Injective p := fun i j a =>
    l.injective (inj ((ml i).trans ((congrArg OnePoint.some a).trans (ml j).symm)))
  obtain ⟨R,hr,sep,h0,h1⟩ := Tent.normal_radius neq zero one
  let d (s : E) := e (u s) - p
  have dt : d t = 0 := sub_self _
  have cu := hu.self_of_nhds.continuousAt
  have near : ∀ᶠ z in 𝓝 t, u z ∈ e.source := cu.eventually (e.open_source.eventually_mem src)
  have dd : ∀ᶠ z in 𝓝 t, DifferentiableAt ℂ d z := by
    filter_upwards [near,hu] with z hz du
    have de := (mdifferentiable_chart (I := 𝓘(ℂ, LabelSpace F)) (u t)).mdifferentiableAt hz
    exact (mdifferentiableAt_iff_differentiableAt.mp (de.comp z du)).sub_const p
  have small : ∀ᶠ z in 𝓝 t, Tent.size (d z) < R := by
    have h : Tent.size (d t) < R := by simpa [dt,Tent.size] using hr
    exact (Tent.cont_size.continuousAt.comp dd.self_of_nhds.continuousAt).eventually (gt_mem_nhds h)
  let a : E → SphereMarking S := fun z => ⟨m.trans (Tent.maps p R (d z)),
    ((Positive.of_marking hm).trans (Positive.of_marking (Tent.positive p R (d z)))).marking⟩
  have ca : ContinuousAt (markedPoint F ∘ a) t := continuousMark a
    (Tent.local_joint p m (dd.mono fun _ h => h.continuousAt) small)
  have ax : a t = ⟨m,hm⟩ := by
    apply Subtype.ext
    change m.trans (Tent.maps p R (d t)) = m
    rw [dt,Tent.zero]
    rfl
  have ax' : (markedPoint F ∘ a) t = u t := by rw [comp_apply,ax]; exact base.symm
  have aid := ca.eventually (e.open_source.eventually_mem
    (show (markedPoint F ∘ a) t ∈ e.source by rwa [ax']))
  refine ⟨a,?_,?_,_,p,R,d,hr,dt,dd,?_⟩
  case refine_3 =>
    intro z
    rw [ax]
  · filter_upwards [small,dd] with z sm dz
    intro b
    exact (Tent.hol p sm (m b)).comp z dz.mdifferentiableAt
  filter_upwards [near,aid,small] with z hz az sm
  apply e.injOn hz az
  obtain ⟨n,hn,eq,na,nb,nc,nl⟩ := repr (u t) ((markedPoint F ∘ a) z) az
  change TeichmullerSpace.mk ((a z).property.marked F.P) = TeichmullerSpace.mk (hn.marked F.P) at eq
  have clean : ∃ g : Y ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ ∀ k : F.P, g ((a z).val k) = n k := by
    obtain ⟨g,dg,_,H,_⟩ := TeichmullerSpace.mk_eq_mk.mp eq
    let := (hn.marked F.P).topology
    exact ⟨g,dg,fun k => (H.eq_fst 1 k.property).symm.trans (H.apply_one k)⟩
  obtain ⟨g,dg,fix⟩ := clean
  have ax0 : (a z).val x = ((0 : ℂ) : Y) := by
    change Tent.maps p R (d z) (m x) = _
    rw [ma,Tent.fixed h0]
  have ax1 : (a z).val y = ((1 : ℂ) : Y) := by
    change Tent.maps p R (d z) (m y) = _
    rw [mb,Tent.fixed h1]
  have axinf : (a z).val c = (∞ : Y) := by
    change Tent.maps p R (d z) (m c) = _
    rw [mc,Tent.infinity]
  have inj' := (a z).val.injective.comp (Subtype.val_injective (p := (· ∈ F.P)))
  have id := fixes_three dg (inj'.ne xy) (inj'.ne xc) (inj'.ne yc)
    ((fix x).trans (na.trans ax0.symm)) ((fix y).trans (nb.trans ax1.symm))
    ((fix c).trans (nc.trans axinf.symm))
  funext i
  apply OnePoint.coe_injective
  have li : (a z).val (l i) = ((e (u z) i : ℂ) : Y) := by
    change Tent.maps p R (d z) (m (l i)) = _
    rw [ml]
    change Tent.maps p R (d z) (p i) = _
    rw [Tent.place sep sm]
    simp [d]
  exact li.symm.trans ((id _).symm.trans ((fix (l i)).trans (nl i)))

/-- The forward implication of the motion criterion requires only
continuity of the projection on jointly continuous families. -/
theorem motion_forward (F : ThurstonMap S) (t : E) (u : E → TeichmullerSpace S F.P) :
    letI := teichMetric F
    letI := teichAtlas F
    (∀ (a : E → SphereMarking S), (∀ᶠ z in 𝓝 t, ∀ x : S,
      ContinuousAt (fun p : E × S => (a p.1).val p.2) (z,x)) → ContinuousAt (markedPoint F ∘ a) t) →
    (∀ᶠ z in 𝓝 t, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ, LabelSpace F) u z) →
    ∃ a : E → SphereMarking S, SphereMotionAt t a ∧ u =ᶠ[𝓝 t] markedPoint F ∘ a := by
  let := teichMetric F
  let := teichAtlas F
  intro c hu
  obtain ⟨a,ha,e,_⟩ := tent_motion_forward F t u c hu
  exact ⟨a,ha,e⟩

end Surface
end
