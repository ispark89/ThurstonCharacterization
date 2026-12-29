/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Labels
public import Foundations.SurfaceTopology.Isotopy.MotionPaths

@[expose] public section
/-! # Countability of the fibres of the labelled quotient

Normalize at three marks and transport three-point rigidity to obtain
an isotopy fixing infinity. Its finite labels trace a path in a second
countable function space. Nearby label paths with the same endpoints
give the same marked surface by local corrections along the isotopy.
-/
open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Thurston.Sphere OnePoint Manifold unitInterval
noncomputable section
namespace Surface
namespace LabelPaths
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted

theorem countable_code {T : Type*} {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (f : T → X) (sep : ∀ t, ∀ᶠ x in 𝓝 (f t), ∀ s, f s = x → t = s) : Countable T := by
  have d : IsDiscrete (range f) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro _ ⟨t,rfl⟩
    obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (sep t)
    refine ⟨U,op,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨mem,mem_range_self _⟩)⟩
    rintro _ ⟨h,⟨s,rfl⟩⟩
    exact congrArg f (sub h s rfl).symm
  let := isDiscrete_iff_discreteTopology.mp d
  let : Countable (range f) := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  exact Function.Injective.countable (f := Set.rangeFactorization f)
    (fun t s h => (sep t).self_of_nhds s (congrArg Subtype.val h.symm))

variable {S : Type} [TopologicalSpace S]

theorem anchored [ChartedSpace Plane S] {m n : S ≃ₜ Y} (hm : PositiveMarking m) (hn : PositiveMarking n)
    {a b c : S} (ma : m a = ((0:ℂ):Y)) (mb : m b = ((1:ℂ):Y)) (mc : m c = ∞)
    (na : n a = ((0:ℂ):Y)) (nb : n b = ((1:ℂ):Y)) (nc : n c = ∞) :
    SurfaceIsotopicRel m.toContinuousMap n.toContinuousMap {c} := by
  let u := Quadratic.shift 1
  have pu : PositiveMarking u := Quadratic.positive_shift 1
  let v := (u.trans m.symm).trans n
  have pv : PositiveMarking v := (((Positive.of_marking pu).trans
    (Positive.of_marking hm).symm).trans (Positive.of_marking hn)).marking
  have eq : TeichmullerSpace.mk (pu.marked Basilica.F.P) =
      TeichmullerSpace.mk (pv.marked Basilica.F.P) :=
    (three_points_rigid Basilica.F Basilica.three_marks.le).elim _ _
  obtain ⟨e,he,_,H,hH⟩ := TeichmullerSpace.mk_eq_mk.mp eq
  change Y ≃ₜ Y at e
  have fix (p : Y) (hp : p ∈ Basilica.F.P) : e (u p) = n (m.symm (u p)) :=
    (H.eq_fst 1 hp).symm.trans (H.apply_one p)
  have fa : e ((0:ℂ):Y) = ((0:ℂ):Y) := by
    have d := fix Basilica.minusOne (by rw [Basilica.postcritical_eq]; exact Or.inr (Or.inr rfl))
    rw [show u Basilica.minusOne = ((0:ℂ):Y) from congrArg OnePoint.some (neg_add_cancel (1:ℂ)),
      ← ma,m.symm_apply_apply,ma,na] at d
    exact d
  have fb : e ((1:ℂ):Y) = ((1:ℂ):Y) := by
    have d := fix Basilica.zeroPt (by rw [Basilica.postcritical_eq]; exact Or.inr (Or.inl rfl))
    rw [show u Basilica.zeroPt = ((1:ℂ):Y) from congrArg OnePoint.some (zero_add (1:ℂ)),
      ← mb,m.symm_apply_apply,mb,nb] at d
    exact d
  have fc : e ∞ = ∞ := by
    have d := fix ∞ (by rw [Basilica.postcritical_eq]; exact Or.inl rfl)
    rw [show u ∞ = ∞ from rfl,← mc,m.symm_apply_apply,mc,nc] at d
    exact d
  have E : e = Homeomorph.refl Y := by
    ext z
    exact fixes_three he (by simp) (by simp) (by simp) fa fb fc z
  have iso : SurfaceIsotopicRel (u.trans e).toContinuousMap v.toContinuousMap Basilica.F.P :=
    ⟨H,hH⟩
  rw [E] at iso
  have d := iso.precomposeHomeo (P:={c}) (m.trans u.symm) (by
    rintro z (rfl : z = c)
    rw [Homeomorph.trans_apply,mc,show u.symm ∞ = ∞ from rfl,Basilica.postcritical_eq]
    exact Or.inl rfl)
  convert d using 1
  · ext z; exact (u.apply_symm_apply (m z)).symm
  · ext z; simp [v]


structure Track (c : S) where
  a : I → S ≃ₜ Y
  joint : Continuous (fun z : I × S => a z.1 z.2)
  pin : ∀ t, a t c = ∞

namespace Track

variable {c : S} (A : Track c) {P : Set S}

theorem avoid (t : I) {x : S} (hx : x ≠ c) : A.a t x ∈ south.source := by
  rw [south_source]
  exact fun e => hx ((A.a t).injective (e.trans (A.pin t).symm))

theorem cont_label {x : S} (hx : x ≠ c) : Continuous (fun t => south (A.a t x)) :=
  south.continuousOn.comp_continuous (A.joint.comp (continuous_id.prodMk continuous_const))
    (fun t => A.avoid t hx)

def path (P : Set S) : C(I, ↥(P \ {c}) → ℂ) :=
  ⟨fun t i => south (A.a t i),continuous_pi (fun i => A.cont_label i.property.2)⟩

theorem coe_path (t : I) (i : ↥(P \ {c})) : ((A.path P t i) : Y) = A.a t i :=
  south.left_inv (A.avoid t i.property.2)

theorem inj (P : Set S) (t : I) : Function.Injective (A.path P t) := by
  intro i j eq
  exact Subtype.ext ((A.a t).injective (by rw [← A.coe_path t i,← A.coe_path t j,eq]))

variable [CompactSpace S] [T2Space S]

theorem stable (P : Set S) [Fintype ↥(P \ {c})] :
    ∀ᶠ q in 𝓝 (A.path P), ∀ B : Track c, B.path P = q → A.a 0 = B.a 0 →
      (∀ x ∈ P, A.a 1 x = B.a 1 x) →
        SurfaceIsotopicRel (A.a 1).toContinuousMap (B.a 1).toContinuousMap P := by
  filter_upwards [Tent.correct (A.path P) (A.inj P)] with q near
  rintro B rfl start fin
  have s : B.path P 0 = A.path P 0 := by funext i; simp [path,start]
  have f : B.path P 1 = A.path P 1 := by
    funext i; exact congrArg south (fin _ i.property.1).symm
  obtain ⟨g,cg,sg,eg,inf,place⟩ := near s f
  let a (t : I) := (A.a t).trans (g t)
  have h : SurfaceIsotopicRel (a 1).toContinuousMap (B.a 1).toContinuousMap P := by
    apply Tent.relative_path (a:=a) (b:=B.a) _ (cg.comp (continuous_fst.prodMk A.joint)) B.joint
    · intro t x hx
      by_cases h : x = c
      · simp [a,h,A.pin,B.pin,inf]
      · let i : ↥(P \ {c}) := ⟨x,hx,h⟩
        have p := place t i
        rw [A.coe_path,B.coe_path] at p
        exact p
    · ext z; simp [a,sg,start]
  rwa [show a 1 = A.a 1 by ext x; simp [a,eg]] at h

end Track


theorem of_iso {m n : S ≃ₜ Y} {c : S} (mc : m c = ∞)
    (iso : SurfaceIsotopicRel m.toContinuousMap n.toContinuousMap {c}) :
    ∃ A : Track c, A.a 0 = m ∧ A.a 1 = n := by
  obtain ⟨H,hH⟩ := iso
  let A : Track c := ⟨fun t => (hH t).homeomorph _,H.continuous,
    fun t => (H.eq_fst t (mem_singleton c)).trans mc⟩
  exact ⟨A,Homeomorph.ext H.apply_zero,Homeomorph.ext H.apply_one⟩

end LabelPaths
open LabelPaths
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]

theorem countable_fiber (F : ThurstonMap S) (x : TeichmullerSpace S F.P) :
    (proj F ⁻¹' {proj F x}).Countable := by
  rcases le_total (F.P.ncard) 3 with hp | hp
  · exact Set.Subsingleton.countable (fun a _ b _ => (three_points_rigid F hp).elim a b)
  obtain ⟨o⟩ := Labels.order_exists F hp
  let := teichMetric F
  let := teichAtlas F
  obtain ⟨m,hm,rfl,ma,mb,mc,_⟩ := o.repr x x (mem_chart_source _ _)
  let W := proj F ⁻¹' {proj F (TeichmullerSpace.mk (hm.marked F.P))}
  have choose_track (y : W) : ∃ A : Track (o.c : S), A.a 0 = m ∧
      (∀ p ∈ F.P, A.a 1 p = m p) ∧ ∃ hA : PositiveMarking (A.a 1),
        TeichmullerSpace.mk (hA.marked F.P) = y.val := by
    obtain ⟨n,hn,eq⟩ := sphere_representative F y.val
    have same : proj F (TeichmullerSpace.mk (hn.marked F.P)) =
        proj F (TeichmullerSpace.mk (hm.marked F.P)) := by rw [← eq]; exact y.property
    obtain ⟨e,he,hi,fix⟩ :=
      Labels.of_rel (M := hn.marked F.P) (N := hm.marked F.P) (Labels.relation same)
    change Y ≃ₜ Y at e
    let b := n.trans e
    have pb : PositiveMarking b := positive_of_biholomorph (hn.marked F.P) e he hi
    change ∀ p ∈ F.P, b p = m p at fix
    have iso := anchored hm pb ma mb mc ((fix _ o.a.property).trans ma)
      ((fix _ o.b.property).trans mb) ((fix _ o.c.property).trans mc)
    obtain ⟨A,s,f⟩ := of_iso mc iso
    refine ⟨A,s,by rw [f]; exact fix,?_⟩
    rw [f,eq]
    refine ⟨pb,Eq.symm (TeichmullerSpace.mk_eq_mk.mpr ⟨e,he,hi,?_⟩)⟩
    exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => b.isHomeomorph⟩
  choose T start ends pos rep using choose_track
  let : Fintype ↥(F.P \ {(o.c:S)}) := (F.pcf.sdiff (t:={(o.c : S)})).fintype
  apply countable_coe_iff.mp
  apply countable_code (fun y : W => (T y).path F.P)
  intro y
  filter_upwards [(T y).stable F.P] with q near
  intro z h
  have iso := near (T z) h ((start y).trans (start z).symm)
    (fun p hp => (ends y p hp).trans (ends z p hp).symm)
  apply Subtype.ext
  rw [← rep y,← rep z]
  exact TeichmullerSpace.mk_eq_mk.mpr
    ⟨Homeomorph.refl Y,mdifferentiable_id,mdifferentiable_id,iso⟩

end Surface
end
