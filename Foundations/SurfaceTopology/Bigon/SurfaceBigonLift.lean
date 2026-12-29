/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.BigonCorners
public import Foundations.HyperbolicSurfaces.Representatives.GeodesicCurves

@[expose] public section
open Surface.Disk Surface.Curves
/-! # Descent of empty bigons through universal coverings

The disk is empty with respect to the *full* inverse images of the
two curves, not merely with respect to the two chosen lifts.
Deck transformations are obtained from the ordinary lifting theorem.
-/
open Set Function Topology Surface Thurston Metric
open scoped unitInterval
noncomputable section
namespace Surface.Bigon

/-- Two points in a fiber of a simply connected covering are related
by a deck homeomorphism, and any deck homeomorphism fixing a point is
the identity. -/
theorem universal_deck_at {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
    [SimplyConnectedSpace T] [LocallyPathConnectedSpace T] {p : T → S}
    (cov : IsCoveringMap p) {x y : T} (eq : p x = p y) :
    ∃ h : T ≃ₜ T, h x = y ∧ ∀ z, p (h z) = p z := by
  let P : C(T,S) := ⟨p,cov.continuous⟩
  obtain ⟨u,⟨uy,up⟩,_⟩ := cov.existsUnique_continuousMap_lifts P x y eq.symm
  obtain ⟨v,⟨vx,vp⟩,_⟩ := cov.existsUnique_continuousMap_lifts P y x eq
  change p ∘ (u : T → T) = p at up
  change p ∘ (v : T → T) = p at vp
  have vu : v ∘ u = id := cov.eq_of_comp_eq
    (v.continuous.comp u.continuous) continuous_id
    (by rw [← comp_assoc,vp,up,comp_id]) x (by simp [uy,vx])
  have uv : u ∘ v = id := cov.eq_of_comp_eq
    (u.continuous.comp v.continuous) continuous_id
    (by rw [← comp_assoc,up,vp,comp_id]) y (by simp [uy,vx])
  let h : T ≃ₜ T := ⟨⟨u,v,congrFun vu,congrFun uv⟩,u.continuous,v.continuous⟩
  exact ⟨h,uy,congrFun up⟩

/-- Uniqueness of a deck transformation from its value at one point. -/
theorem deck_eq_id_of_fixed {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
    [PreconnectedSpace T] {p : T → S} (cov : IsCoveringMap p)
    (h : T ≃ₜ T) (over : ∀ z, p (h z) = p z) {x : T} (fix : h x = x) :
    ∀ z, h z = z :=
  congrFun (cov.eq_of_comp_eq h.continuous continuous_id (funext over) x fix)

/-- The interior of an embedded closed disk is connected. -/
theorem _root_.Surface.Disk.DiskRegion.interior_connected {T : Type} [TopologicalSpace T]
    {B : Set T} (R : DiskRegion B) : IsConnected (interior B) := by
  let f : ball (0:ℂ) 1 → T := fun z =>
    (R.e ⟨z.val,ball_subset_closedBall z.property⟩).val
  have cf : Continuous f := continuous_subtypeVal.comp
    (R.e.continuous.comp (continuous_subtypeVal.subtype_mk _))
  have eq : range f = interior B := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      apply (R.interior_eq _).mpr
      have hz := z.property
      rw [mem_ball,dist_zero_right] at hz
      exact hz
    · intro hx
      let z := R.e.symm ⟨x,interior_subset hx⟩
      have hn : ‖z.val‖ < 1 := (R.interior_eq z).mp (by simpa [z] using hx)
      have hz : z.val ∈ ball (0:ℂ) 1 := by simpa [mem_ball,dist_zero_right] using hn
      exact ⟨⟨z.val,hz⟩,by simp [f,z]⟩
  rw [← eq]
  let : ConnectedSpace (ball (0:ℂ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_ball (x := (0:ℂ)) zero_lt_one)
  exact isConnected_range cf

/-- A disk whose interior avoids a closed obstacle and whose entire
frontier belongs to the obstacle is the closure of one complementary
component.  In fact its interior is exactly that component. -/
theorem _root_.Surface.Disk.DiskRegion.complement_component {T : Type} [TopologicalSpace T] [T2Space T]
    {B K : Set T} (R : DiskRegion B) (bd : frontier B ⊆ K)
    (clear : Disjoint (interior B) K) {x : T} (hx : x ∈ interior B) :
    connectedComponentIn Kᶜ x = interior B := by
  have bc := (isCompact_iff_compactSpace.mpr R.e.compactSpace).isClosed
  have sub : interior B ⊆ Kᶜ := fun _ h => fun k => disjoint_left.mp clear h k
  have le : interior B ⊆ connectedComponentIn Kᶜ x :=
    R.interior_connected.isPreconnected.subset_connectedComponentIn hx sub
  have cover : Kᶜ ⊆ interior B ∪ Bᶜ := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inl (by by_contra ni; exact hz (bd ⟨subset_closure h,ni⟩))
    · exact Or.inr h
  have dis : Disjoint (interior B) Bᶜ :=
    disjoint_left.mpr (fun _ h k => k (interior_subset h))
  exact Subset.antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union
    isOpen_interior bc.isOpen_compl dis ((connectedComponentIn_subset _ _).trans cover)
    ⟨x,mem_connectedComponentIn (sub hx),hx⟩) le

/-- An empty disk with boundary in the pulled-back obstacle projects
injectively provided the projection is already injective on its
boundary. This is the covering-space descent step: an overlap of
interiors forces equal complementary components, and consequently a
deck transformation fixing a boundary point. -/
theorem _root_.Surface.Disk.DiskRegion.injective_projection {T S : Type} [TopologicalSpace T]
    [T2Space T] [TopologicalSpace S] [SimplyConnectedSpace T]
    [LocallyPathConnectedSpace T] {p : T → S} (cov : IsCoveringMap p)
    {B : Set T} (R : DiskRegion B) {K : Set S}
    (bd : frontier B ⊆ p ⁻¹' K) (clear : Disjoint (interior B) (p ⁻¹' K))
    (edge : InjOn p (frontier B)) : InjOn p B := by
  intro x hx y hy eq
  by_cases xi : x ∈ interior B
  · have yi : y ∈ interior B := by
      by_contra ni
      apply disjoint_left.mp clear xi
      change p x ∈ K
      rw [eq]
      exact bd ⟨subset_closure hy,ni⟩
    obtain ⟨h,he,over⟩ := universal_deck_at cov eq
    have hc : closure (interior B) = B := R.closure_interior
    have iEq : h '' interior B = interior B := by
      have pre : h '' (p ⁻¹' K) = p ⁻¹' K := by
        ext z
        constructor
        · rintro ⟨w,hw,rfl⟩
          change p (h w) ∈ K
          rwa [over w]
        · intro hz
          refine ⟨h.symm z,?_,h.apply_symm_apply z⟩
          change p (h.symm z) ∈ K
          rw [← over (h.symm z),h.apply_symm_apply]
          exact hz
      have co : IsPreconnected (h '' interior B) :=
        R.interior_connected.isPreconnected.image h h.continuous.continuousOn
      have sub : h '' interior B ⊆ (p ⁻¹' K)ᶜ := by
        rintro _ ⟨z,hz,rfl⟩ hh
        apply disjoint_left.mp clear hz
        change p z ∈ K
        rw [← over z]
        exact hh
      have iy : y ∈ h '' interior B := ⟨x,xi,he⟩
      have R' : DiskRegion (h '' B) :=
        ⟨R.e.trans (h.image B),fun z => by
          rw [← h.image_interior]
          exact (h.injective.mem_set_image).trans (R.interior_eq z)⟩
      have iB : interior (h '' B) = h '' interior B := (h.image_interior B).symm
      have bd' : frontier (h '' B) ⊆ p ⁻¹' K := by
        rw [← h.image_frontier,← pre]
        exact image_mono bd
      have clear' : Disjoint (interior (h '' B)) (p ⁻¹' K) := by
        rw [iB]
        exact disjoint_left.mpr (fun _ hi hk => sub hi hk)
      have e1 := R.complement_component bd clear yi
      have e2 := R'.complement_component bd' clear' (iB.symm ▸ iy)
      rw [iB] at e2
      exact e2.symm.trans e1
    have B' : h '' B = B := by
      calc
        h '' B = h '' closure (interior B) := congrArg (fun U => h '' U) hc.symm
        _ = B := by rw [h.image_closure,iEq,hc]
    have bEq : h '' frontier B = frontier B := by rw [h.image_frontier,B']
    let q : UnitDisk := ⟨1,by simp [UnitDisk,mem_closedBall,dist_zero_right]⟩
    let z := (R.e q).val
    have zB : z ∈ B := (R.e q).property
    have zb : z ∈ frontier B :=
      ⟨subset_closure zB,fun h => by have := (R.interior_eq q).mp h; norm_num [q] at this⟩
    have hb : h z ∈ frontier B := bEq ▸ mem_image_of_mem h zb
    have fix := edge hb zb (over z)
    exact (deck_eq_id_of_fixed cov h over fix x).symm.trans he
  · have xb : x ∈ frontier B := ⟨subset_closure hx,xi⟩
    have yn : y ∉ interior B := by
      intro i
      apply disjoint_left.mp clear i
      change p y ∈ K
      rw [← eq]
      exact bd xb
    exact edge xb ⟨subset_closure hy,yn⟩ eq

/-- A lifted simple arc lying above an embedded circle projects
injectively if it never returns to its projected initial point.
The arc may be in any covering, not just a universal cover. -/
theorem lifted_arc_injective {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
    [T2Space S] {p : T → S} (cov : IsCoveringMap p) {C : Set S}
    (hc : Nonempty (C ≃ₜ Circle)) {x y : T} (a : Path x y) (ia : Injective a)
    (sub : range a ⊆ p ⁻¹' C)
    (noReturn : ∀ t : I, t ≠ 0 → p (a t) ≠ p x) :
    Injective (p ∘ a) := by
  let f := walk hc.some.symm
  have hf := walk_simple hc.some.symm
  have fr : range f = C := walk_range _
  have af (t : I) : p (a t) ∈ range f := fr.symm ▸ sub (mem_range_self t)
  obtain ⟨r,hr⟩ := af 0
  let F : C(I,range f) := ⟨fun t => ⟨p (a t),af t⟩,
    (cov.continuous.comp a.continuous).subtype_mk _⟩
  obtain ⟨u,up,u0⟩ := hf.cover.exists_path_lifts F r (Subtype.ext hr.symm)
  have proj (t : I) : f (u t) = p (a t) := congrArg Subtype.val (congrFun up t)
  obtain ⟨v,⟨v0,vp⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (⟨f,hf.cont⟩ : C(ℝ,S)) r (a 0) hr.symm
  have eq : v ∘ u = a := cov.eq_of_comp_eq (v.continuous.comp u.continuous)
    a.continuous (funext (fun t => (congrFun vp (u t)).trans (proj t))) 0 (by simpa [u0] using v0)
  have ui : Injective u := fun s t h => ia (by
    rw [← eq]; exact congrArg v h)
  have no (t : I) (ht : t ≠ 0) : f (u t) ≠ f (u 0) := by
    rw [proj,proj,a.source]
    exact noReturn t ht
  have span : |u 1 - u 0| < 1 := by
    rw [abs_lt]
    constructor
    · by_contra! h
      obtain ⟨t,ht⟩ := intermediate_value_univ (1:I) 0 u.continuous
        (show u 0 - 1 ∈ Icc (u 1) (u 0) from ⟨by linarith,by linarith⟩)
      have ne : t ≠ 0 := fun e => by rw [e] at ht; linarith
      apply no t ne
      rw [ht]
      simpa using hf.period.sub_eq (u 0)
    · by_contra! h
      obtain ⟨t,ht⟩ := intermediate_value_univ (0:I) 1 u.continuous
        (show u 0 + 1 ∈ Icc (u 0) (u 1) from ⟨by linarith,by linarith⟩)
      have ne : t ≠ 0 := fun e => by rw [e] at ht; linarith
      exact no t ne (ht ▸ hf.period (u 0))
  have bound (s t : I) : |u s - u t| < 1 := by
    have hspan := abs_lt.mp span
    rw [abs_lt]
    rcases u.continuous.strictMono_of_inj_boundedOrder' ui with m|m
    · have lo (z : I) : u 0 ≤ u z := m.monotone (unitInterval.nonneg _)
      have hi (z : I) : u z ≤ u 1 := m.monotone (unitInterval.le_one _)
      constructor <;> linarith [lo s,lo t,hi s,hi t]
    · have lo (z : I) : u 1 ≤ u z := m.antitone (unitInterval.le_one _)
      have hi (z : I) : u z ≤ u 0 := m.antitone (unitInterval.nonneg _)
      constructor <;> linarith [lo s,lo t,hi s,hi t]
  intro s t est
  obtain ⟨n,hn⟩ := hf.inj (u s) (u t) ((proj s).trans (est.trans (proj t).symm))
  have h := abs_lt.mp (bound s t)
  have hn' : (-1:ℝ) < n ∧ (n:ℝ) < 1 := by constructor <;> linarith
  have n0 : n = 0 := by
    have h₁ : (-1:ℤ) < n := by exact_mod_cast hn'.1
    have h₂ : n < 1 := by exact_mod_cast hn'.2
    omega
  exact ui (by simpa [n0] using hn)


/-- A bigon empty with respect to the full inverse images of two
Jordan curves descends to an embedded empty bigon on the base
surface if its two vertices project to different points.

In particular the injectivity of the projection on the disk is a
conclusion, not an additional hypothesis. -/
theorem EmbeddedBigon.descend {T S : Type} [TopologicalSpace T] [T2Space T]
    [ChartedSpace Plane T] [SimplyConnectedSpace T] [LocallyPathConnectedSpace T]
    [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    {p : T → S} (cov : IsCoveringMap p) {P C D : Set S}
    (E : EmbeddedBigon (p ⁻¹' P) (p ⁻¹' C) (p ⁻¹' D))
    (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (distinct : p E.x ≠ p E.y) :
    Nonempty (EmbeddedBigon P C D) := by
  have ha : range E.a ⊆ p ⁻¹' C ∩ E.B := E.first.symm.subset
  have hb : range E.b ⊆ p ⁻¹' D ∩ E.B := E.second.symm.subset
  have xa : E.x ∈ range E.a := ⟨0,E.a.source⟩
  have xb : E.x ∈ range E.b := ⟨0,E.b.source⟩
  have ya : E.y ∈ range E.a := ⟨1,E.a.target⟩
  have yb : E.y ∈ range E.b := ⟨1,E.b.target⟩
  have endinj {z w : T} (hz : z ∈ ({E.x,E.y} : Set T))
      (hw : w ∈ ({E.x,E.y} : Set T)) (eq : p z = p w) : z = w := by
    simp only [mem_insert_iff,mem_singleton_iff] at hz hw
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
    · rfl
    · exact (distinct eq).elim
    · exact (distinct eq.symm).elim
    · rfl
  have ap : Injective (p ∘ E.a) := by
    apply lifted_arc_injective cov hc E.a E.ia (ha.trans inter_subset_left)
    intro t ht eq
    have m : E.a t ∈ p ⁻¹' D := by
      change p (E.a t) ∈ D
      rw [eq]
      exact (hb xb).1
    have n : E.a t ∈ range E.b := E.second.subset ⟨m,(ha (mem_range_self _)).2⟩
    rcases E.meet.subset ⟨mem_range_self _,n⟩ with h|h
    · exact ht (E.ia (h.trans E.a.source.symm))
    · exact distinct (eq.symm.trans (congrArg p h))
  have bp : Injective (p ∘ E.b) := by
    apply lifted_arc_injective cov hd E.b E.ib (hb.trans inter_subset_left)
    intro t ht eq
    have m : E.b t ∈ p ⁻¹' C := by
      change p (E.b t) ∈ C
      rw [eq]
      exact (ha xa).1
    have n : E.b t ∈ range E.a := E.first.subset ⟨m,(hb (mem_range_self _)).2⟩
    rcases E.meet.subset ⟨n,mem_range_self _⟩ with h|h
    · exact ht (E.ib (h.trans E.b.source.symm))
    · exact distinct (eq.symm.trans (congrArg p h))
  have mix {z w : T} (hz : z ∈ range E.a) (hw : w ∈ range E.b)
      (eq : p z = p w) : z = w := by
    apply endinj (E.meet.subset ⟨hz,?_⟩) (E.meet.subset ⟨?_,hw⟩) eq
    · apply E.second.subset
      refine ⟨?_,(ha hz).2⟩
      change p z ∈ D
      rw [eq]
      exact (hb hw).1
    · apply E.first.subset
      refine ⟨?_,(hb hw).2⟩
      change p w ∈ C
      rw [← eq]
      exact (ha hz).1
  have edge : InjOn p (frontier E.B) := by
    rw [E.edge]
    intro z hz w hw eq
    rcases hz with hz|hz <;> rcases hw with hw|hw
    · obtain ⟨t,rfl⟩ := hz
      obtain ⟨s,rfl⟩ := hw
      exact congrArg E.a (ap eq)
    · exact mix hz hw eq
    · exact (mix hw hz eq.symm).symm
    · obtain ⟨t,rfl⟩ := hz
      obtain ⟨s,rfl⟩ := hw
      exact congrArg E.b (bp eq)
  let R := DiskRegion.of_homeomorph E.disk
  have bd : frontier E.B ⊆ p ⁻¹' (C ∪ D) := by
    rw [E.edge,preimage_union]
    exact union_subset_union (ha.trans inter_subset_left) (hb.trans inter_subset_left)
  have clear : Disjoint (interior E.B) (p ⁻¹' (C ∪ D)) := by
    refine disjoint_left.mpr fun z zi hz => ?_
    have zb := interior_subset zi
    have zf : z ∈ frontier E.B := by
      rw [E.edge]
      rcases hz with h|h
      · exact Or.inl (E.first.subset ⟨h,zb⟩)
      · exact Or.inr (E.second.subset ⟨h,zb⟩)
    exact zf.2 zi
  have inj := R.injective_projection cov bd clear edge
  let F : UnitDisk → S := fun z => p (E.disk z).val
  have cF : Continuous F := cov.continuous.comp (continuous_subtypeVal.comp E.disk.continuous)
  have iF : Injective F := fun z w h => E.disk.injective (Subtype.ext
    (inj (E.disk z).property (E.disk w).property h))
  have rg : range F = p '' E.B := by
    refine Subset.antisymm (by rintro _ ⟨z,rfl⟩; exact ⟨_,(E.disk z).property,rfl⟩) ?_
    rintro _ ⟨z,zb,rfl⟩
    exact ⟨E.disk.symm ⟨z,zb⟩,by simp [F]⟩
  let e : UnitDisk ≃ₜ p '' E.B :=
    (cF.isClosedEmbedding iF).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rg)
  let R' := DiskRegion.of_homeomorph e
  have he (z : UnitDisk) : (e z).val = p (E.disk z).val := rfl
  have inside (z : T) (hz : z ∈ E.B) :
      p z ∈ interior (p '' E.B) ↔ z ∈ interior E.B := by
    let w := E.disk.symm ⟨z,hz⟩
    have eq : (E.disk w).val = z := by simp [w]
    have eq' : (e w).val = p z := (he w).trans (congrArg p eq)
    have h1 := R'.interior_eq w
    change (e w).val ∈ interior (p '' E.B) ↔ ‖w.val‖ < 1 at h1
    have h2 := R.interior_eq w
    change (E.disk w).val ∈ interior E.B ↔ ‖w.val‖ < 1 at h2
    rw [eq'] at h1
    rw [eq] at h2
    exact h1.trans h2.symm
  have edgeEq : frontier (p '' E.B) = p '' frontier E.B := by
    have bc := (isCompact_iff_compactSpace.mpr E.disk.compactSpace).isClosed
    have ic := (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed
    ext q
    rw [frontier,ic.closure_eq]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,no⟩
      exact ⟨z,⟨subset_closure hz,fun h => no ((inside z hz).mpr h)⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      have zb := bc.closure_eq ▸ hz.1
      exact ⟨⟨z,zb,rfl⟩,fun h => hz.2 ((inside z zb).mp h)⟩
  let a := E.a.map cov.continuous
  let b := E.b.map cov.continuous
  have af : range a = p '' range E.a := by rw [← range_comp]; rfl
  have bf : range b = p '' range E.b := by rw [← range_comp]; rfl
  have first : C ∩ (p '' E.B) = range a := by
    rw [af,← E.first]
    ext q
    constructor
    · rintro ⟨cq,⟨z,zb,rfl⟩⟩
      exact ⟨z,⟨cq,zb⟩,rfl⟩
    · rintro ⟨z,⟨cz,zb⟩,rfl⟩
      exact ⟨cz,⟨z,zb,rfl⟩⟩
  have second : D ∩ (p '' E.B) = range b := by
    rw [bf,← E.second]
    ext q
    constructor
    · rintro ⟨dq,⟨z,zb,rfl⟩⟩
      exact ⟨z,⟨dq,zb⟩,rfl⟩
    · rintro ⟨z,⟨dz,zb⟩,rfl⟩
      exact ⟨dz,⟨z,zb,rfl⟩⟩
  have ee : frontier (p '' E.B) = range a ∪ range b := by
    rw [edgeEq,E.edge,image_union,af,bf]
  have meet : range a ∩ range b = {p E.x,p E.y} := by
    rw [af,bf,← image_pair,← E.meet]
    refine Subset.antisymm ?_ (image_inter_subset _ _ _)
    rintro q ⟨⟨z,hz,rfl⟩,w,hw,eq⟩
    have e := inj (hb hw).2 (ha hz).2 eq
    exact ⟨z,⟨hz,e ▸ hw⟩,rfl⟩
  exact ⟨⟨p '' E.B,e,p E.x,p E.y,a,b,ap,bp,first,second,ee,meet,
    disjoint_left.mpr (by rintro _ ⟨z,hz,rfl⟩ hp; exact disjoint_left.mp E.clear hz hp)⟩⟩


/-- An embedded empty bigon in an open surface subset is also an
embedded empty bigon in the ambient surface. In particular this
transfers a bigon in the punctured surface back to the marked
compactification. -/
theorem EmbeddedBigon.of_openEmbedding {T S : Type} [TopologicalSpace T]
    [TopologicalSpace S] [T2Space S] {p : T → S} (op : IsOpenEmbedding p)
    {P C D : Set S} (E : EmbeddedBigon (p ⁻¹' P) (p ⁻¹' C) (p ⁻¹' D)) :
    Nonempty (EmbeddedBigon P C D) := by
  let F : UnitDisk → S := fun z => p (E.disk z).val
  have cF : Continuous F := op.continuous.comp (continuous_subtypeVal.comp E.disk.continuous)
  have iF : Injective F := fun z w h => E.disk.injective (Subtype.ext (op.injective h))
  have rg : range F = p '' E.B := by
    refine Subset.antisymm (by rintro _ ⟨z,rfl⟩; exact ⟨_,(E.disk z).property,rfl⟩) ?_
    rintro _ ⟨z,zb,rfl⟩
    exact ⟨E.disk.symm ⟨z,zb⟩,by simp [F]⟩
  let e : UnitDisk ≃ₜ p '' E.B :=
    (cF.isClosedEmbedding iF).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rg)
  let a := E.a.map op.continuous
  let b := E.b.map op.continuous
  have af : range a = p '' range E.a := by rw [← range_comp]; rfl
  have bf : range b = p '' range E.b := by rw [← range_comp]; rfl
  have edgeEq : frontier (p '' E.B) = p '' frontier E.B := by
    have cl := (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed
    have pre := op.isOpenMap.preimage_frontier_eq_frontier_preimage op.continuous (p '' E.B)
    rw [op.injective.preimage_image] at pre
    refine Subset.antisymm ?_ ?_
    · intro z hz
      obtain ⟨w,wb,rfl⟩ := (cl.closure_eq ▸ hz.1 : z ∈ p '' E.B)
      exact ⟨w,pre ▸ hz,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      change z ∈ p ⁻¹' frontier (p '' E.B)
      rwa [pre]
  refine ⟨⟨p '' E.B,e,p E.x,p E.y,a,b,op.injective.comp E.ia,
    op.injective.comp E.ib,?_,?_,?_,?_,?_⟩⟩
  · rw [af,← E.first]
    ext q
    constructor
    · rintro ⟨cq,⟨z,hz,rfl⟩⟩; exact ⟨z,⟨cq,hz⟩,rfl⟩
    · rintro ⟨z,⟨cz,zb⟩,rfl⟩; exact ⟨cz,⟨z,zb,rfl⟩⟩
  · rw [bf,← E.second]
    ext q
    constructor
    · rintro ⟨dq,⟨z,hz,rfl⟩⟩; exact ⟨z,⟨dq,hz⟩,rfl⟩
    · rintro ⟨z,⟨dz,zb⟩,rfl⟩; exact ⟨dz,⟨z,zb,rfl⟩⟩
  · rw [edgeEq,E.edge,image_union,af,bf]
  · rw [af,bf,← image_inter op.injective,E.meet,image_pair]
  · apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hp
    exact disjoint_left.mp E.clear hz hp


end Surface.Bigon
end
