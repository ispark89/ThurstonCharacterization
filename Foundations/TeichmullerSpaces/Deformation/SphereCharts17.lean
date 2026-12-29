/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.InfinitesimalInput
public import Foundations.Quasiconformal.Tensor.SphereBase
public import Foundations.TeichmullerSpaces.JointMotion
public import Foundations.SurfaceTopology.Isotopy.MotionPaths

@[expose] public section
open Surface Surface.FiniteType
/-! # Normalized sphere charts from coefficient lifts and label displacements

No local injectivity or continuity of the label projection is assumed.
The surjective derivative of the projection at zero and the inverse
function theorem give small lifts of all nearby points. Joint continuity
of normalized solutions and a path correction by tents identify each such
point with its tent representative. -/
open Surface Thurston Thurston.Sphere Set Function Filter Topology
open scoped Manifold Thurston.Sphere OnePoint unitInterval
noncomputable section
namespace Teichmuller.Deformation
open SphereQuadratic Surface.Beltrami

/-- The infinitesimal right inverse restricted to its finite-dimensional
range and the inverse function theorem give arbitrarily small lifts. -/
theorem Infinitesimal.small_lifts {B Q : Type} {X : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [MetricSpace X] {p : B → X} {m : Q → ℝ} {u : Q → B → ℝ}
    (h : Infinitesimal p m u) (cp : ContinuousAt p 0) {r : B → Prop}
    (hr : ∀ᶠ z in 𝓝 0, r z) : ∀ᶠ x in 𝓝 (p 0), ∃ z, p z = x ∧ r z := by
  obtain ⟨E,_,_,_,c,L,hc,dp,onto,_⟩ := h
  let := FiniteDimensional.completeSpace ℂ E
  obtain ⟨s,hs⟩ := L.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)
  let R := s.toContinuousLinearMap
  let A := (c ∘ p) ∘ R
  let e := ContinuousLinearEquiv.refl ℂ E
  have dA : HasStrictFDerivAt A (e : E →L[ℂ] E) 0 := by
    have hr : L.comp R = (e : E →L[ℂ] E) :=
      ContinuousLinearMap.ext fun x => LinearMap.congr_fun hs x
    rw [← hr]
    exact HasStrictFDerivAt.comp 0 (by rw [map_zero]; exact dp) R.hasStrictFDerivAt
  let inv := dA.localInverse A e 0
  have t : Tendsto c (𝓝 (p 0)) (𝓝 (A 0)) := by
    simpa [A] using hc.continuousAt.tendsto
  have l : Tendsto (R ∘ inv ∘ c) (𝓝 (p 0)) (𝓝 0) := by
    simpa only [map_zero] using (R.continuous.tendsto 0).comp (dA.localInverse_tendsto.comp t)
  obtain ⟨U,hu,b⟩ := hc 2 (by norm_num)
  filter_upwards [hu,l.eventually hr,l.eventually (cp hu),t.eventually dA.eventually_right_inverse]
      with x hx rx px eq
  refine ⟨R (inv (c x)),dist_eq_zero.mp (le_antisymm ?_ dist_nonneg),rx⟩
  have q := (b _ px x hx).1
  change c (p (R (inv (c x)))) = c x at eq
  simpa only [comp_apply,eq,dist_self,mul_zero] using q

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

/-- A fixed choice of the three labels and enumeration of all others. -/
structure LabelOrder (P : Set S) where
  a : P
  b : P
  c : P
  l : Fin (dim 0 P.ncard) ↪ P
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c
  rest : range l = ({a,b,c} : Set P)ᶜ

def LabelOrder.Presents (o : LabelOrder P) (A : Frame S)
    (x : TeichmullerSpace S P) (z : Model 0 P) : Prop :=
  x = TeichmullerSpace.mk (A.pos.marked P) ∧ A.a o.a = ((0 : ℂ) : Y) ∧
    A.a o.b = ((1 : ℂ) : Y) ∧ A.a o.c = ∞ ∧ ∀ i, A.a (o.l i) = ((z i : ℂ) : Y)

def tentFrame {ι : Type} [Fintype ι] (A : Frame S) (p : ι → ℂ) (R : ℝ) (d : ι → ℂ) : Frame S :=
  ⟨A.a.trans (Tent.maps p R d),
    ((Positive.of_marking A.pos).trans (Positive.of_marking (Tent.positive p R d))).marking⟩

def tentPoint (A : Frame S) (p : Model 0 P) (R : ℝ) (d : Model 0 P) :
    TeichmullerSpace S P := TeichmullerSpace.mk ((tentFrame A p R d).pos.marked P)

def SphereChartInputs (fin : P.Finite) (ft : Surface.HasFiniteType S) : Prop :=
  letI := metric fin ft
  (P.ncard < 3 → Subsingleton (TeichmullerSpace S P)) ∧
  (3 ≤ P.ncard → ∃ o : LabelOrder P,
    (∀ x : TeichmullerSpace S P, ∃ A z, o.Presents A x z) ∧
    ∀ A x z, o.Presents A x z →
      ContinuousAt (sphereProjection P A) 0 ∧
      ∀ R : ℝ, 0 < R → ContinuousAt (tentPoint A z R) 0)

open Tent in
private theorem sphere_radius {ι : Type} [Fintype ι] {p : ι → ℂ} (inj : Injective p)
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

omit [CompactSpace S] in
theorem same_labels {o : LabelOrder P} {x : TeichmullerSpace S P}
    {A B : Frame S} {v w : Model 0 P} (h : o.Presents A x v) (k : o.Presents B x w) :
    v = w := by
  obtain ⟨r,ma,mb,mc,ml⟩ := h
  obtain ⟨s,na,nb,nc,nl⟩ := k
  obtain ⟨e,he,_,iso⟩ := TeichmullerSpace.mk_eq_mk.mp (r.symm.trans s)
  change Y ≃ₜ Y at e
  change SurfaceIsotopicRel (A.a.trans e).toContinuousMap B.a.toContinuousMap P at iso
  have fix (p : P) : e (A.a p) = B.a p := eqOn_of_isotopic iso p.property
  have inj := A.a.injective.comp (Subtype.val_injective (p := (· ∈ P)))
  have ident := fixes_three he (inj.ne o.ab) (inj.ne o.ac) (inj.ne o.bc)
    ((fix _).trans (na.trans ma.symm)) ((fix _).trans (nb.trans mb.symm))
    ((fix _).trans (nc.trans mc.symm))
  funext i
  apply OnePoint.coe_injective
  exact (ml i).symm.trans ((ident _).symm.trans ((fix (o.l i)).trans (nl i)))

omit [CompactSpace S] in
theorem small_radius {o : LabelOrder P} {x : TeichmullerSpace S P}
    {A : Frame S} {p : Model 0 P} (h : o.Presents A x p) :
    ∃ R : ℝ, 0 < R ∧ (∀ i j, i ≠ j → R ≤ dist (p i) (p j)) ∧
      ((0 : ℂ) : Y) ∈ Tent.outside p R ∧ ((1 : ℂ) : Y) ∈ Tent.outside p R := by
  obtain ⟨_,ma,mb,_,ml⟩ := h
  have inj := A.a.injective.comp (Subtype.val_injective (p := (· ∈ P)))
  have good (i) : o.l i ∉ ({o.a,o.b,o.c} : Set P) :=
    show o.l i ∈ ({o.a,o.b,o.c} : Set P)ᶜ from o.rest ▸ mem_range_self i
  have one (i) : p i ≠ 1 := fun a => good i (by
    rw [show o.l i = o.b from inj ((ml i).trans ((congrArg OnePoint.some a).trans mb.symm))]
    simp)
  have zero (i) : p i ≠ 0 := fun a => good i (by
    rw [show o.l i = o.a from inj ((ml i).trans ((congrArg OnePoint.some a).trans ma.symm))]
    simp)
  have neq : Injective p := fun i j a =>
    o.l.injective (inj ((ml i).trans ((congrArg OnePoint.some a).trans (ml j).symm)))
  exact sphere_radius neq zero one

def moved (A : Frame S) (μ : Coeff) : Frame S :=
  ⟨(deform ⟨A.a,A.pos⟩ (inDisk μ)).val,(deform ⟨A.a,A.pos⟩ (inDisk μ)).property⟩

def movedLabels (o : LabelOrder P) (A : Frame S) (μ : Coeff) : Model 0 P :=
  fun i => south ((moved A μ).a (o.l i))

omit [CompactSpace S] in
theorem moved_spec {o : LabelOrder P} {x : TeichmullerSpace S P}
    {A : Frame S} {p : Model 0 P} (h : o.Presents A x p) (μ : Coeff) :
    o.Presents (moved A μ) (sphereProjection P A μ) (movedLabels o A μ) := by
  obtain ⟨_,ma,mb,mc,ml⟩ := h
  obtain ⟨a,b,c⟩ := normalized (inDisk μ)
  have e (i : S) : (moved A μ).a i = (solution (inDisk μ)).val (A.a i) := rfl
  refine ⟨rfl,by rw [e,ma,a],by rw [e,mb,b],by rw [e,mc,c],?_⟩
  intro i
  apply (Motion.coe_south _).symm
  rw [e,ml]
  exact fun k => OnePoint.coe_ne_infty _ ((solution (inDisk μ)).val.injective (k.trans c.symm))

omit [CompactSpace S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S] in
theorem moved_zero (A : Frame S) : (moved A 0).a = A.a := by
  change A.a.trans (solution (inDisk 0)).val = A.a
  rw [solution_origin]
  rfl

omit [CompactSpace S] in
theorem moved_origin {o : LabelOrder P} {x : TeichmullerSpace S P}
    {A : Frame S} {p : Model 0 P} (h : o.Presents A x p) : movedLabels o A 0 = p := by
  funext i
  rw [movedLabels,moved_zero,h.2.2.2.2 i,south_coe]

omit [CompactSpace S] in
theorem tent_spec {o : LabelOrder P} {x : TeichmullerSpace S P}
    {A : Frame S} {p : Model 0 P} (h : o.Presents A x p) {R : ℝ}
    (sep : ∀ i j, i ≠ j → R ≤ dist (p i) (p j))
    (h0 : ((0 : ℂ) : Y) ∈ Tent.outside p R) (h1 : ((1 : ℂ) : Y) ∈ Tent.outside p R)
    {z : Model 0 P} (sm : Tent.size (z - p) < R) :
    o.Presents (tentFrame A p R (z - p)) (tentPoint A p R (z - p)) z := by
  have e (j : S) : (tentFrame A p R (z - p)).a j = Tent.maps p R (z - p) (A.a j) := rfl
  refine ⟨rfl,by rw [e,h.2.1,Tent.fixed h0],by rw [e,h.2.2.1,Tent.fixed h1],
    by rw [e,h.2.2.2.1,Tent.infinity],?_⟩
  intro i
  rw [e,h.2.2.2.2 i,Tent.place sep sm,Pi.sub_apply,add_sub_cancel]

omit [CompactSpace S] in
theorem agree_labels {o : LabelOrder P} {x y : TeichmullerSpace S P}
    {A B : Frame S} {z : Model 0 P} (h : o.Presents A x z) (k : o.Presents B y z) :
    ∀ i ∈ P, A.a i = B.a i := by
  intro i hi
  let j : P := ⟨i,hi⟩
  change A.a j = B.a j
  by_cases m : j ∈ ({o.a,o.b,o.c} : Set P)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
    rcases m with e|e|e
    · rw [e,h.2.1,k.2.1]
    · rw [e,h.2.2.1,k.2.2.1]
    · rw [e,h.2.2.2.1,k.2.2.2.1]
  obtain ⟨r,e⟩ := (show j ∈ range o.l by rw [o.rest]; exact m)
  rw [← e,h.2.2.2.2 r,k.2.2.2.2 r]

omit [CompactSpace S] in
theorem point_eq {P : Set S} {A B : Frame S}
    (iso : SurfaceIsotopicRel A.a.toContinuousMap B.a.toContinuousMap P) :
    TeichmullerSpace.mk (A.pos.marked P) = TeichmullerSpace.mk (B.pos.marked P) :=
  TeichmullerSpace.mk_eq_mk.mpr
      ⟨Homeomorph.refl Y,(show MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (id : Y → Y) from mdifferentiable_id),(show MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (id : Y → Y) from mdifferentiable_id),iso⟩

omit [CompactSpace S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S] in
theorem tent_joint (A : Frame S) (p : Model 0 P) (R : ℝ) (D : I → Model 0 P)
    (cd : Continuous D) (sm : ∀ t, Tent.size (D t) < R) :
    Continuous (fun z : I × S => (tentFrame A p R (D z.1)).a z.2) :=
  (Tent.joint p cd sm).comp (continuous_fst.prodMk (A.a.continuous.comp continuous_snd))

theorem frame_path {o : LabelOrder P} {U V : I → Frame S}
    (u v : I → TeichmullerSpace S P) (w : I → Model 0 P)
    (start : (U 0).a = (V 0).a)
    (cu : Continuous (fun z : I × S => (U z.1).a z.2))
    (cv : Continuous (fun z : I × S => (V z.1).a z.2))
    (hu : ∀ t, o.Presents (U t) (u t) (w t))
    (hv : ∀ t, o.Presents (V t) (v t) (w t)) : u 1 = v 1 := by
  have iso := Tent.relative_path (a := fun t => (U t).a) (b := fun t => (V t).a)
    (P := P) start cu cv (fun t => agree_labels (hu t) (hv t))
  exact (hu 1).1.trans ((point_eq (P := P) (A := U 1) (B := V 1) iso).trans (hv 1).1.symm)

omit [CompactSpace S] [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S] in
theorem tent_zero (A : Frame S) (p : Model 0 P) (R : ℝ) :
    (tentFrame A p R 0).a = A.a := by
  change A.a.trans (Tent.maps p R 0) = A.a
  rw [Tent.zero]
  rfl

private theorem local_chart_of_labels {T : Type*} {V : Type} [TopologicalSpace T] [TopologicalSpace V]
    (f : T → V) (cf : Continuous f) (op : IsOpenMap f)
    (loc : ∀ x : T, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ A : ChartedSpace V T, ∀ x : T, ⇑(A.chartAt x) = f := by
  have h : IsLocalHomeomorph f := by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    obtain ⟨U,hU,j⟩ := loc x
    obtain ⟨D,sub,o,hx⟩ := mem_nhds_iff.mp hU
    refine ⟨D,o.mem_nhds hx,IsOpenEmbedding.of_continuous_injective_isOpenMap
      (cf.comp continuous_subtypeVal) ?_ (op.comp o.isOpenMap_subtypeVal)⟩
    exact fun i j' e => Subtype.ext (j (sub i.property) (sub j'.property) e)
  choose a mem same using (show ∀ x, ∃ a : OpenPartialHomeomorph T V, x ∈ a.source ∧ f = ⇑a from h)
  exact ⟨⟨range a,a,mem,fun x => mem_range_self x⟩,fun x => (same x).symm⟩

end Teichmuller.Deformation
end
