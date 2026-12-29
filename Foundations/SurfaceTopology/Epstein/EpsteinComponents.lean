/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Topology.LocalAtTarget
public import Foundations.SurfaceTopology.Epstein.EpsteinCut
@[expose] public section
open HyperbolicSurface.Representatives Surface.Disk Surface.Separation
open Set Function Topology Surface Thurston Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]

namespace Cut
variable (D : Cut S)

def incl (x : D.extSet) : ↥((D.level mid)ᶜ) := ⟨x.val,by
  rintro ⟨z,h⟩
  change D.b (z,mid) = x.val at h
  have a := (D.at_end z mid).mp (h.symm ▸ x.property)
  rcases a with e|e <;> have := congrArg Subtype.val e <;> norm_num [mid] at this⟩

/-- On the complement of the core there is no need to choose a path
between the poles. Each half collar retracts to its own pole. -/
theorem off_core :
    ∃ R : C(↥((D.level mid)ᶜ),D.caps.Space), ∀ x, R (D.incl x) = D.caps.q x := by
  let W := (D.level mid)ᶜ
  let T := D.b ⁻¹' W
  let j : T → W := W.restrictPreimage D.b
  let π : C(D.extSet ⊕ T,W) := ⟨Sum.elim D.incl j,
    (continuous_subtypeVal.subtype_mk _).sumElim
      ((D.b.continuous.comp continuous_subtypeVal).subtype_mk _)⟩
  have cl : IsClosedMap D.incl :=
    D.closed_ext.isClosedMap_subtypeVal.codRestrict (fun x => (D.incl x).property)
  have onto : Surjective π := by
    intro x
    by_cases h : x.val ∈ range D.b
    · obtain ⟨y,e⟩ := h
      have hy : D.b y ∈ W := e.symm ▸ x.property
      exact ⟨Sum.inr ⟨y,hy⟩,Subtype.ext e⟩
    · exact ⟨Sum.inl ⟨x,Or.inl (Or.inl h)⟩,Subtype.ext rfl⟩
  have qm : IsQuotientMap π :=
    (cl.sumElim (IsClosedMap.restrictPreimage D.b.continuous.isClosedMap W)).isQuotientMap π.continuous onto
  let t : T → I := fun y => y.val.2
  have ct : Continuous t := continuous_subtypeVal.snd
  let w := fun y => if t y < mid then D.cap false else D.cap true
  have cw : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have ne : t y ≠ mid := by
      intro e
      apply y.property
      exact ⟨y.val.1,congrArg D.b (Prod.ext rfl e.symm)⟩
    rcases ne.lt_or_gt with l|r
    · apply (continuousAt_const (y:=D.cap false)).congr
      filter_upwards [(isOpen_lt ct continuous_const).mem_nhds l] with z hz
      exact (ite_eq_left hz).symm
    · apply (continuousAt_const (y:=D.cap true)).congr
      filter_upwards [(isOpen_lt continuous_const ct).mem_nhds r] with z hz
      exact (ite_eq_right (not_lt.mpr (le_of_lt hz))).symm
  let g : C(D.extSet ⊕ T,D.caps.Space) :=
    ⟨Sum.elim D.caps.q w,continuous_quotient_mk'.sumElim cw⟩
  have agree (x : D.extSet) (y : T) (e : x.val = D.b y.val) : D.caps.q x = w y := by
    have a := (D.at_end y.val.1 y.val.2).mp (e ▸ x.property)
    rcases a with h|h
    · have eq : x = D.edge false y.val.1 := Subtype.ext (e.trans (congrArg D.b (Prod.ext rfl h)))
      rw [eq,D.cap_eq]; unfold w; rw [ite_eq_left (show t y < mid by
        change y.val.2 < mid; rw [h]; exact show (0:ℝ) < 1/2 by norm_num)]
    · have eq : x = D.edge true y.val.1 := Subtype.ext (e.trans (congrArg D.b (Prod.ext rfl h)))
      rw [eq,D.cap_eq]; unfold w; rw [ite_eq_right (show ¬ t y < mid by
        change ¬ y.val.2 < mid; rw [h]; exact show ¬ (1:ℝ) < 1/2 by norm_num)]
  have fac : FactorsThrough g π := by
    rintro (x|x) (y|y) e
    · exact congrArg D.caps.q (Subtype.ext (congrArg (Subtype.val : W → S) e))
    · exact agree x y (congrArg Subtype.val e)
    · exact (agree y x (congrArg Subtype.val e.symm)).symm
    · exact congrArg w (Subtype.ext (D.inj (congrArg Subtype.val e)))
  exact ⟨qm.lift g fac,fun x => congrArg (fun k => k (Sum.inl x)) (qm.lift_comp g fac)⟩

/-- The capped space need not be assumed locally path connected. -/
theorem clopen_component (y : D.caps.Space) : IsClopen (pathComponent y) := by
  obtain ⟨R,hR⟩ := D.off_core
  let W := (D.level mid)ᶜ
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace Plane S
  have : LocallyPathConnectedSpace W := (D.closed_level mid).isOpen_compl.locallyPathConnectedSpace
  have ci : Continuous D.incl := continuous_subtypeVal.subtype_mk _
  have op (A : Set W) (s : ∀ x ∈ A, ∀ z, Joined x z → z ∈ A) : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have c : IsClopen (pathComponent x) := by
      rw [pathComponent_eq_connectedComponent]; exact isClopen_connectedComponent
    exact mem_of_superset (c.isOpen.mem_nhds (mem_pathComponent_self x)) (fun z h => s x hx z h)
  have co : IsClopen (R ⁻¹' pathComponent y) := by
    constructor
    · apply isOpen_compl_iff.mp
      exact op _ (fun _ hx _ h hz => hx (Joined.trans hz (h.symm.map R.continuous)))
    · exact op _ (fun _ hx _ h => Joined.trans hx (h.map R.continuous))
  apply (isQuotientMap_quotient_mk' (s:=D.caps.rel)).isClopen_preimage.mp
  have eq : D.caps.q = R ∘ D.incl := (funext hR).symm
  change IsClopen (D.caps.q ⁻¹' pathComponent y)
  rw [eq]; exact co.preimage ci

omit [ChartedSpace Plane S] in
/-- If the cap points are in different path components, an essential
second curve bounds a disk containing exactly one cap. -/
theorem one_of_separated {g : ℝ → S} (out : Disjoint (range D.b) (range g))
    (essential : ¬ BoundsDisk (range g))
    (sep : ¬ Joined (D.cap false) (D.cap true))
    {k : C(UnitDisk,D.caps.Space)} (inj : Injective k)
    (bd : k '' {z | ‖z.val‖ = 1} = range (D.beta out)) :
    ∃! i, D.cap i ∈ range k := by
  obtain ⟨i,hi⟩ := D.disk_hits_cap out essential inj bd
  have no (l : D.cap false ∈ range k) (r : D.cap true ∈ range k) : False := by
    obtain ⟨x,hx⟩ := l
    obtain ⟨y,hy⟩ := r
    have pc : PathConnectedSpace UnitDisk :=
      isPathConnected_iff_pathConnectedSpace.mp ((convex_closedBall (0:ℂ) 1).isPathConnected
        (Metric.nonempty_closedBall.mpr zero_le_one))
    apply sep
    rw [← hx,← hy]
    exact (show Joined x y from ⟨PathConnectedSpace.somePath _ _⟩).map k.continuous
  refine ⟨i,hi,?_⟩
  intro j hj
  cases i <;> cases j
  · rfl
  · exact (no hi hj).elim
  · exact (no hj hi).elim
  · rfl


/-- The exceptional spherical component after compression is treated
directly by the existing sphere version of Jordan–Schoenflies. -/
theorem sphere_disk {X : Type} [TopologicalSpace X] [T2Space X]
    (s : X ≃ₜ OnePoint ℂ) {v : ℝ → X} (hv : Simple v) : BoundsDisk (range v) := by
  obtain ⟨e,eq⟩ := round_sphere_circle (C:=s '' range v)
    ⟨(s.image _).symm.trans hv.circle.some⟩
  let a := s.trans e
  let b : UnitDisk → X := fun z => a.symm (OnePoint.some z.val)
  have c : Continuous b := a.symm.continuous.comp (OnePoint.continuous_coe.comp continuous_subtypeVal)
  refine ⟨⟨b,c⟩,fun _ _ h => Subtype.ext (OnePoint.coe_injective (a.symm.injective h)),?_⟩
  have same : a '' range v = OnePoint.some '' Metric.sphere (0:ℂ) 1 := by
    change (e ∘ s) '' _ = _; rw [image_comp,eq]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [← a.injective.mem_set_image,same]
    exact ⟨z.val,by simpa using (show ‖z.val‖ = 1 from hz),(a.apply_symm_apply _).symm⟩
  · intro hx
    obtain ⟨z,hz,e⟩ := (show a x ∈ OnePoint.some '' Metric.sphere (0:ℂ) 1 by
      rw [← same]; exact mem_image_of_mem a hx)
    exact ⟨⟨z,Metric.sphere_subset_closedBall hz⟩,by simpa using hz,
      show a.symm (OnePoint.some z) = x by rw [e,a.symm_apply_apply]⟩

def PlaneOrSphere (X : Type) [TopologicalSpace X] : Prop :=
  (∃ p : ℂ → X, IsCoveringMap p ∧ Surjective p) ∨ Nonempty (X ≃ₜ OnePoint ℂ)

/-- The disk step of Epstein 2.4. In particular the sphere case does
not require a planar universal covering of the capped component. -/
theorem disk_step {f g : ℝ → S} (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (level : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (model : PlaneOrSphere (pathComponent (D.beta out 0))) :
    BoundsDisk (range (D.beta out)) := by
  have : T2Space D.caps.Space := D.caps.hausdorff
  rcases model with ⟨p,cov,surj⟩|⟨s⟩
  · exact D.component_disk hf hg free level out (D.clopen_component _) cov surj
  let Y := pathComponent (D.beta out 0)
  have hs := D.off_simple hg out
  let v : ℝ → Y := fun t => ⟨D.beta out t,
    (show Joined (0:ℝ) t from ⟨PathConnectedSpace.somePath _ _⟩).map hs.cont⟩
  have hv : Simple v :=
    ⟨hs.cont.subtype_mk _,fun t => Subtype.ext (hs.period t),
      fun i j e => hs.inj i j (congrArg (Subtype.val : Y → _) e)⟩
  obtain ⟨k,ki,kb⟩ := sphere_disk s.some hv
  refine ⟨⟨Subtype.val ∘ k,continuous_subtypeVal.comp k.continuous⟩,Subtype.val_injective.comp ki,?_⟩
  change (Subtype.val ∘ k) '' _ = _
  rw [image_comp,kb,← range_comp]; rfl

/-- The full disk and pole count, before ruling out the double-cap case. -/
theorem disk_and_poles {f g : ℝ → S} (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (level : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (essential : ¬ BoundsDisk (range g))
    (model : PlaneOrSphere (pathComponent (D.beta out 0))) :
    ∃ k : C(UnitDisk,D.caps.Space), Injective k ∧
      k '' {z | ‖z.val‖ = 1} = range (D.beta out) ∧
      (∃ i, D.cap i ∈ range k) ∧
      (∀ i z, k z = D.cap i → ‖z.val‖ < 1) ∧
      ((¬ Joined (D.cap false) (D.cap true)) → ∃! i, D.cap i ∈ range k) := by
  obtain ⟨k,ki,kb⟩ := D.disk_step hf hg free level out model
  refine ⟨k,ki,kb,D.disk_hits_cap out essential ki kb,?_,
    fun h => D.one_of_separated out essential h ki kb⟩
  intro i z e
  have le : ‖z.val‖ ≤ 1 := by simpa only [UnitDisk,Metric.mem_closedBall,dist_zero_right] using z.property
  apply lt_of_le_of_ne le
  intro h
  apply D.caps_off_boundary out i
  rw [← kb]; exact ⟨z,h,e⟩
end Cut
end Surface.Epstein
end
open Surface.Epstein
#print axioms Cut.clopen_component
#print axioms Cut.one_of_separated
#print axioms Cut.disk_and_poles
