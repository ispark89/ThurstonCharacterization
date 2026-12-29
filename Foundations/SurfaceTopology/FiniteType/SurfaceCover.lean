/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import TeichmullerSpace
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section
/-! # Marked finite covers of surfaces of different genera

Source and target are compactifications. All branch values must be
among the finitely many marked points P. The full inverse image is
marked on the source. No assumption on the number of sheets is needed.
The isotopy argument generalizes the self-map proof in
TeichmullerSpace.Isotopy, with no dynamical assumptions.
-/
open Surface Thurston Set Topology
open scoped Manifold ContDiff
noncomputable section
namespace Surface.FiniteType

structure MarkedCover (S T : Type) [TopologicalSpace S] [TopologicalSpace T] where
  f : S → T
  continuous : Continuous f
  P : Set T
  pcf : P.Finite
  fiber_finite : ∀ y, (f ⁻¹' {y}).Finite
  puncturedCover : IsCoveringMap (Pᶜ.restrictPreimage f)

namespace MarkedCover
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  [T2Space S] [CompactSpace S] [T2Space T] (F : MarkedCover S T)

omit [T2Space S] [CompactSpace S] [T2Space T] in
theorem finite_source : (F.f ⁻¹' F.P).Finite :=
  F.pcf.preimage' (fun x _ => F.fiber_finite x)

omit [T2Space S] [CompactSpace S] [T2Space T] in
/-- Given an isotopy H from the identity fixing the marked points, lift
H(t, F(x)) with initial value x. The lift takes values in the punctured domain.
Extending it over the removed points is a separate step. -/
theorem liftOnComplement {u : T ≃ₜ T}
    (H : ContinuousMap.HomotopyRel (Homeomorph.refl T).toContinuousMap u.toContinuousMap F.P)
    (hH : ∀ t : unitInterval, IsHomeomorph (fun x : T => H (t, x))) :
    ∃ V : ContinuousMap (unitInterval × ↥(F.f ⁻¹' F.Pᶜ)) ↥(F.f ⁻¹' F.Pᶜ),
      (∀ x, V (0, x) = x) ∧ ∀ t x, F.f (V (t, x)) = H (t, F.f x) := by
  let E := ↥(F.f ⁻¹' F.Pᶜ)
  have outside (t : unitInterval) (x : E) : H (t, F.f x) ∈ F.Pᶜ := by
    intro h
    have he : H (t, H (t, F.f x)) = H (t, F.f x) := H.eq_fst t h
    have he' : H (t, F.f x) = F.f x := (hH t).injective he
    exact x.property (he' ▸ h)
  let G : ContinuousMap (unitInterval × E) ↥(F.Pᶜ) :=
    ⟨fun p => ⟨H (p.1, F.f p.2), outside p.1 p.2⟩,
      (H.continuous.comp
        (continuous_fst.prodMk (F.continuous.comp
          (continuous_subtypeVal.comp continuous_snd)))).subtype_mk _⟩
  let i := ContinuousMap.id E
  have start : ∀ x : E, G (0, x) = F.Pᶜ.restrictPreimage F.f (i x) :=
    fun x => Subtype.ext (H.apply_zero (F.f x))
  refine ⟨F.puncturedCover.liftHomotopy G i start,
    F.puncturedCover.liftHomotopy_zero G i start, ?_⟩
  intro t x
  exact congrArg Subtype.val (congrFun (F.puncturedCover.liftHomotopy_lifts G i start) (t, x))

/-- A path family starting at the identity and projecting continuously is
jointly continuous along a fixed point. Separate the point from the rest of
its finite fiber. Compactness in time keeps all nearby paths in the union
of the two neighborhoods, and connectedness keeps them on the correct side. -/
private theorem continuousAt_fixed {K : unitInterval × S → S}
    (proj : Continuous (F.f ∘ K)) (paths : ∀ y, Continuous fun t => K (t, y))
    (start : ∀ y, K (0, y) = y) {x : S} (fix : ∀ t, K (t, x) = x)
    (t : unitInterval) : ContinuousAt K (t, x) := by
  rw [continuousAt_def]
  intro A hA
  rw [fix] at hA
  obtain ⟨B, hBA, hBo, hxB⟩ := mem_nhds_iff.mp hA
  obtain ⟨U, V, hU, hV, hxu, hrest, hdis⟩ :=
    normal_separation (isClosed_singleton (x := x))
      ((F.fiber_finite (F.f x)).sdiff (t := {x})).isClosed disjoint_sdiff_right
  let W := U ∩ B
  have hxW : x ∈ W := ⟨hxu rfl, hxB⟩
  have hW : IsOpen W := hU.inter hBo
  let O := (F.f '' (W ∪ V)ᶜ)ᶜ
  have hO : IsOpen O :=
    (F.continuous.isClosedMap _ (hW.union hV).isClosed_compl).isOpen_compl
  have hfx : F.f x ∈ O := by
    rintro ⟨y, hy, h⟩
    by_cases e : y = x
    · subst y
      exact hy (Or.inl hxW)
    exact hy (Or.inr (hrest ⟨h, e⟩))
  have htube : (univ : Set unitInterval) ×ˢ ({x} : Set S) ⊆ (F.f ∘ K) ⁻¹' O := by
    rintro ⟨s, y⟩ ⟨_, hy⟩
    have : y = x := hy
    subst y
    change F.f (K (s, x)) ∈ O
    rwa [fix]
  obtain ⟨I, D, _, hD, hI, hxD, hsub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hO.preimage proj) htube
  apply Filter.mem_of_superset
    ((isOpen_univ.prod (hD.inter hW)).mem_nhds
      (show (t, x) ∈ (univ : Set unitInterval) ×ˢ (D ∩ W) from ⟨trivial, hxD rfl, hxW⟩))
  rintro ⟨s, y⟩ ⟨_, hyD, hyW⟩
  have hpath : range (fun r => K (r, y)) ⊆ W ∪ V := by
    rintro _ ⟨r, rfl⟩
    have hz : F.f (K (r, y)) ∈ O :=
      hsub (show (r, y) ∈ I ×ˢ D from ⟨hI trivial, hyD⟩)
    exact by_contra fun hn => hz ⟨_, hn, rfl⟩
  have stay := (isPreconnected_range (paths y)).subset_left_of_subset_union
    hW hV (hdis.mono_left inter_subset_left) hpath ⟨y, ⟨0, start y⟩, hyW⟩
  exact hBA (stay (show K (s, y) ∈ range (fun r => K (r, y)) from ⟨s, rfl⟩)).2

/-- Lift a relative isotopy from the identity through the branched cover.
Every point of the full preimage of P stays fixed. -/
theorem liftIsotopy {u : T ≃ₜ T}
    (H : ContinuousMap.HomotopyRel (Homeomorph.refl T).toContinuousMap u.toContinuousMap F.P)
    (hH : ∀ t : unitInterval, IsHomeomorph (fun x : T => H (t, x))) :
    ∃ K : ContinuousMap (unitInterval × S) S, (∀ x, K (0, x) = x) ∧
      (∀ t x, F.f (K (t, x)) = H (t, F.f x)) ∧
      (∀ t x, F.f x ∈ F.P → K (t, x) = x) ∧
      ∀ t, IsHomeomorph (fun x => K (t, x)) := by
  classical
  obtain ⟨V, hzero, hcomm⟩ := F.liftOnComplement H hH
  let E := F.f ⁻¹' F.Pᶜ
  let K : unitInterval × S → S := fun p =>
    if h : p.2 ∈ E then (V (p.1, ⟨p.2, h⟩)).val else p.2
  have onE (t : unitInterval) (x : S) (h : x ∈ E) :
      K (t, x) = (V (t, ⟨x, h⟩)).val := by simp only [K, dite_eq_left h]
  have fix (t : unitInterval) (x : S) (h : F.f x ∈ F.P) : K (t, x) = x := by
    have hn : x ∉ E := fun he => he h
    simp only [K, dite_eq_right hn]
  have start (x : S) : K (0, x) = x := by
    by_cases h : F.f x ∈ F.P
    · exact fix 0 x h
    rw [onE 0 x h, hzero]
  have comm (t : unitInterval) (x : S) : F.f (K (t, x)) = H (t, F.f x) := by
    by_cases h : F.f x ∈ F.P
    · rw [fix t x h]
      exact (H.eq_fst t h).symm
    rw [onE t x h]
    exact hcomm t ⟨x, h⟩
  have proj : Continuous (F.f ∘ K) := by
    have eq : F.f ∘ K = fun p => H (p.1, F.f p.2) := funext fun p => comm p.1 p.2
    rw [eq]
    exact H.continuous.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd))
  have paths (x : S) : Continuous (fun t => K (t, x)) := by
    by_cases h : F.f x ∈ F.P
    · simp only [fun t => fix t x h]
      exact continuous_const
    simp only [fun t => onE t x h]
    exact continuous_subtypeVal.comp (V.continuous.comp (continuous_id.prodMk continuous_const))
  have hc : Continuous K := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t, x⟩
    by_cases h : F.f x ∈ F.P
    · exact F.continuousAt_fixed proj paths start (fun s => fix s x h) t
    let D : Set (unitInterval × S) := Prod.snd ⁻¹' E
    have hopen : IsOpen D :=
      ((show IsOpen F.Pᶜ from F.pcf.isClosed.isOpen_compl).preimage
        F.continuous).preimage continuous_snd
    apply ContinuousOn.continuousAt (s := D) _ (hopen.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    let j : D → unitInterval × ↥E := fun p => (p.val.1, ⟨p.val.2, p.property⟩)
    have hj : Continuous j := by unfold j; fun_prop
    have eq : D.domRestrict K = fun p => (V (j p)).val :=
      funext fun p => onE p.val.1 p.val.2 p.property
    rw [eq]
    exact continuous_subtypeVal.comp (V.continuous.comp hj)
  refine ⟨⟨K, hc⟩, start, comm, fix, ?_⟩
  intro t
  let v : S → S := fun x => K (t, x)
  have inj : Function.Injective v := by
    intro x y he
    have eq : F.f x = F.f y := (hH t).injective (by
      rw [← comm, ← comm]
      exact congrArg F.f he)
    by_cases hx : F.f x ∈ F.P
    · have hy : F.f y ∈ F.P := eq ▸ hx
      exact (fix t x hx).symm.trans (he.trans (fix t y hy))
    have hy : y ∈ E := fun h => hx (eq.symm ▸ h)
    let a : ↥E := ⟨x, hx⟩
    let b : ↥E := ⟨y, hy⟩
    have same : (fun s => V (s, a)) = (fun s => V (s, b)) := by
      apply F.puncturedCover.eq_of_comp_eq
        (V.continuous.comp (continuous_id.prodMk continuous_const))
        (V.continuous.comp (continuous_id.prodMk continuous_const)) _ t
      · apply Subtype.ext
        exact (onE t x hx).symm.trans (he.trans (onE t y hy))
      · funext s
        apply Subtype.ext
        exact (hcomm s a).trans ((congrArg (fun z => H (s, z)) eq).trans (hcomm s b).symm)
    have e : V (0, a) = V (0, b) := congrFun same 0
    rw [hzero, hzero] at e
    exact congrArg Subtype.val e
  -- Lift the orbit through y at time t. Its initial point maps to y.
  have surj : Function.Surjective v := by
    intro y
    by_cases hy : F.f y ∈ F.P
    · exact ⟨y, fix t y hy⟩
    obtain ⟨z,hz⟩ := (hH t).surjective (F.f y)
    change H (t, z) = F.f y at hz
    have zoff : z ∉ F.P := fun h => hy (hz ▸ (show H (t,z) ∈ F.P from (H.eq_fst t h).symm ▸ h))
    have outside (s : unitInterval) : H (s,z) ∈ F.Pᶜ := by
      intro h
      have e := (hH s).injective (show H (s,H (s,z)) = H (s,z) from H.eq_fst s h)
      exact zoff (e ▸ h)
    let γ : C(unitInterval, ↥(F.Pᶜ)) :=
      ⟨fun s => ⟨H (s,z),outside s⟩,
        (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
    let : ContractibleSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
    let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    obtain ⟨W,⟨wt,hw⟩,_⟩ := F.puncturedCover.existsUnique_continuousMap_lifts
      γ t ⟨y,hy⟩ (Subtype.ext hz.symm)
    have init : F.f (W 0) = z :=
      (congrArg Subtype.val (congrFun hw 0)).trans (H.apply_zero z)
    have same : (fun s => V (s,W 0)) = W := by
      apply F.puncturedCover.eq_of_comp_eq
        (V.continuous.comp (continuous_id.prodMk continuous_const)) W.continuous _ 0 (hzero _)
      rw [hw]
      funext s
      apply Subtype.ext
      exact (hcomm s (W 0)).trans (congrArg (fun a => H (s,a)) init)
    refine ⟨W 0, (onE t _ (W 0).property).trans ?_⟩
    exact congrArg Subtype.val ((congrFun same t).trans wt)
  let e := Equiv.ofBijective v ⟨inj, surj⟩
  have he : Continuous e := hc.comp (continuous_const.prodMk continuous_id)
  exact he.homeoOfEquivCompactToT2.isHomeomorph

/-- Descent for arbitrary finite covers, with every inverse image fixed. -/
theorem liftsToPreimage :
    ∀ u : T ≃ₜ T, SurfaceIsotopicRel u.toContinuousMap (Homeomorph.refl T).toContinuousMap F.P →
      ∃ v : S ≃ₜ S, SurfaceIsotopicRel v.toContinuousMap
        (Homeomorph.refl S).toContinuousMap (F.f ⁻¹' F.P) ∧ ∀ x, F.f (v x) = u (F.f x) := by
  rintro u ⟨H, hH⟩
  obtain ⟨K, h0, comm, fix, homeo⟩ :=
    F.liftIsotopy H.symm (fun t => hH (unitInterval.symm t))
  let v := (homeo 1).homeomorph (fun x => K (1, x))
  let G : ContinuousMap.HomotopyRel (Homeomorph.refl S).toContinuousMap v.toContinuousMap (F.f ⁻¹' F.P) :=
    { toFun := K
      continuous_toFun := K.continuous
      map_zero_left := h0
      map_one_left := fun _ => rfl
      prop' := fun t x hx => fix t x hx }
  exact ⟨v, ⟨G.symm, fun t => homeo (unitInterval.symm t)⟩,
    fun x => (comm 1 x).trans (H.symm.apply_one (F.f x))⟩


attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic

variable [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  [SecondCountableTopology T] [ConnectedSpace T] [ChartedSpace Plane T] [OrientedSurface T]

/-- The map in coordinates of two marked compactifications. -/
def inModel {P : Set T} {Q : Set S}
    (A : MarkedRiemannSurface T P) (B : MarkedRiemannSurface S Q) : B.X → A.X :=
  A.f ∘ F.f ∘ B.f.symm

omit [CompactSpace S] in
theorem model_finite {P : Set T} {Q : Set S} (A : MarkedRiemannSurface T P)
    (B : MarkedRiemannSurface S Q) (y : A.X) :
    ((F.inModel A B) ⁻¹' {y}).Finite := by
  apply ((F.fiber_finite (A.f.symm y)).image B.f).subset
  intro x hx
  exact ⟨_, A.f.eq_symm_apply.mpr hx, B.f.apply_symm_apply x⟩

/-- The graph of the marked conformal pullback. -/
def Graph (τ : TeichmullerSpace T F.P) (υ : TeichmullerSpace S (F.f ⁻¹' F.P)) : Prop :=
  ∃ (A : MarkedRiemannSurface T F.P) (B : MarkedRiemannSurface S (F.f ⁻¹' F.P)),
    TeichmullerSpace.mk A = τ ∧ TeichmullerSpace.mk B = υ ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F.inModel A B)

/-- The lifted isotopy removes the marking discrepancy. Holomorphicity
of a finite cover lift at branch points is supplied by mdiff_of_lift. -/
theorem single_valued {τ : TeichmullerSpace T F.P} {υ ν : TeichmullerSpace S (F.f ⁻¹' F.P)}
    (h : F.Graph τ υ) (k : F.Graph τ ν) : υ = ν := by
  obtain ⟨A,B,a,b,r⟩ := h
  obtain ⟨C,D,c,d,g⟩ := k
  obtain ⟨e,de,di,mark⟩ := TeichmullerSpace.mk_eq_mk.mp (a.trans c.symm)
  let u := (A.f.trans e).trans C.f.symm
  have hu : SurfaceIsotopicRel u.toContinuousMap (Homeomorph.refl T).toContinuousMap F.P := by
    have posted := mark.postcomp C.f.symm
    have h : C.f.symm.toContinuousMap.comp C.f.toContinuousMap =
        (Homeomorph.refl T).toContinuousMap := by
      ext x
      exact C.f.symm_apply_apply x
    rw [h] at posted
    exact posted
  obtain ⟨v,hv,sq⟩ := F.liftsToPreimage u hu
  let L := B.f.symm.trans (v.trans D.f)
  have comm (x : B.X) : F.inModel C D (L x) = e (F.inModel A B x) := by
    change C.f (F.f (D.f.symm (D.f (v (B.f.symm x))))) = _
    rw [Homeomorph.symm_apply_apply,sq]
    exact C.f.apply_symm_apply _
  have rev (x : D.X) : F.inModel A B (L.symm x) = e.symm (F.inModel C D x) := by
    apply e.injective
    rw [← comm,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  rw [← b,← d]
  apply TeichmullerSpace.mk_eq_mk.mpr
  have ff (x : C.X) : ((e ∘ F.inModel A B) ⁻¹' {x}).Finite := by
    apply (F.model_finite A B (e.symm x)).subset
    exact fun _ hx => e.eq_symm_apply.mpr hx
  have fg (x : A.X) : ((e.symm ∘ F.inModel C D) ⁻¹' {x}).Finite := by
    apply (F.model_finite C D (e x)).subset
    exact fun _ hx => e.symm_apply_eq.mp hx
  refine ⟨L, mdiff_of_lift L (de.comp r) g comm ff,
    mdiff_of_lift L.symm (di.comp g) r rev fg, ?_⟩
  have first : (B.f.trans L).toContinuousMap =
      D.f.toContinuousMap.comp v.toContinuousMap := by
    ext x
    change D.f (v (B.f.symm (B.f x))) = D.f (v x)
    rw [Homeomorph.symm_apply_apply]
  rw [first]
  exact hv.postcomp D.f

/-- A Thurston map is a special case, without any restriction on its orbifold. -/
def ofThurston (G : ThurstonMap S) : MarkedCover S S where
  f := G.f
  continuous := G.continuous
  P := G.P
  pcf := G.pcf
  fiber_finite := G.fiber_finite
  puncturedCover := G.puncturedCover

theorem full_agrees (G : ThurstonMap S) {x : TeichmullerSpace S G.P}
    {y : TeichmullerSpace S (G.f ⁻¹' G.P)} (h : (ofThurston G).Graph x y) :
    G.fullPullback x = y := by
  obtain ⟨A,B,a,b,r⟩ := h
  apply (G.full_graph _ _).mp
  refine ⟨A, B, a, b, B.f, _, ⟨ContinuousMap.HomotopyRel.refl _ _, fun _ => B.f.isHomeomorph⟩, r, ?_⟩
  intro z
  change A.f (G.f (B.f.symm (B.f z))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

end MarkedCover
end Surface.FiniteType
end
