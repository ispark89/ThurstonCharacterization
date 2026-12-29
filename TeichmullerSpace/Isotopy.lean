/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Lift
public import TeichmullerSpace.Descent

@[expose] public section

/-!
# Isotopy lifting across the branch points

The extended lift is the identity on the full preimage of the postcritical set.
A compactness argument proves joint continuity at each of those points.
-/

open Surface Set Topology

namespace Thurston.ThurstonMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [T2Space S] [CompactSpace S] (F : ThurstonMap S)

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

omit [T2Space S] [CompactSpace S] in
/-- A lift of a homeomorphism fixing P, injective on the total space and
fixing the omitted points, is automatically onto by counting sheets. -/
private theorem onto_lift {a v : S → S} (ha : Function.Surjective a)
    (haP : ∀ x ∈ F.P, a x = x) (hv : Function.Injective v)
    (hvP : ∀ x, F.f x ∈ F.P → v x = x) (comm : ∀ x, F.f (v x) = a (F.f x)) :
    Function.Surjective v := by
  intro y
  by_cases hy : F.f y ∈ F.P
  · exact ⟨y, hvP y hy⟩
  obtain ⟨z, hz⟩ := ha (F.f y)
  have hout : z ∉ F.P := fun h => hy (hz ▸ (show a z ∈ F.P from (haP z h).symm ▸ h))
  have hmap : MapsTo v ↑(F.fiber_finite z).toFinset ↑(F.fiber_finite (F.f y)).toFinset := by
    intro x hx
    have eq : F.f x = z := (F.fiber_finite z).mem_toFinset.mp hx
    apply (F.fiber_finite (F.f y)).mem_toFinset.mpr
    change F.f (v x) = F.f y
    rw [comm, eq, hz]
  have hcount : (F.fiber_finite (F.f y)).toFinset.card ≤ (F.fiber_finite z).toFinset.card := by
    rw [← ncard_eq_toFinset_card _ (F.fiber_finite (F.f y)),
      ← ncard_eq_toFinset_card _ (F.fiber_finite z),
      F.card_fiber_off_P hy, F.card_fiber_off_P hout]
  obtain ⟨x, _, e⟩ := Finset.surjOn_of_injOn_of_card_le v hmap hv.injOn hcount
    (show y ∈ ↑(F.fiber_finite (F.f y)).toFinset from
      (F.fiber_finite (F.f y)).mem_toFinset.mpr rfl)
  exact ⟨x, e⟩

/-- Lift a relative isotopy from the identity through the branched cover.
Every point of the full preimage of P stays fixed. -/
theorem liftIsotopy {u : S ≃ₜ S}
    (H : ContinuousMap.HomotopyRel (Homeomorph.refl S).toContinuousMap u.toContinuousMap F.P)
    (hH : ∀ t : unitInterval, IsHomeomorph (fun x : S => H (t, x))) :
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
  have surj : Function.Surjective v :=
    F.onto_lift (hH t).surjective (fun _ h => H.eq_fst t h) inj (fix t) (comm t)
  let e := Equiv.ofBijective v ⟨inj, surj⟩
  have he : Continuous e := hc.comp (continuous_const.prodMk continuous_id)
  exact he.homeoOfEquivCompactToT2.isHomeomorph

/-- The topological input to descent is a theorem for Thurston maps. -/
theorem liftsToPreimage : LiftsTo F.f F.P (F.f ⁻¹' F.P) := by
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

theorem liftsIsotopies : LiftsIsotopies F.f F.P := by
  intro u hu
  obtain ⟨v, hv, eq⟩ := F.liftsToPreimage u hu
  exact ⟨v, hv.mono F.P_subset_preimage, eq⟩

variable [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S]

/-- To define pullback for a Thurston map, it now suffices to supply
existence and uniqueness of the pulled-back surface over a fixed target. -/
theorem pullbackData
    (existence : ∀ M : MarkedRiemannSurface S F.P, ∃ N, PullbackPair F.f M N)
    (uniqueness : ∀ {M N L : MarkedRiemannSurface S F.P},
      PullbackPair F.f M N → PullbackPair F.f M L → TeichEquivalent N L) :
    PullbackData F.f F.P :=
  ⟨existence, F.liftsIsotopies, uniqueness⟩

end Thurston.ThurstonMap
