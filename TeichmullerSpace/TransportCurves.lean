/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.RelTransport
public import TeichmullerSpace.ComponentsIsotopy

@[expose] public section

/-! # Transporting obstructions through a Thurston equivalence

The target marking a transports the multicurve. The source marking b
transports each component in each inverse image, and the isotopy between
the markings identifies the corresponding rows of the two matrices.
-/

open Surface Set
variable {S T X : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace X]
  {P C D : Set S} {Q : Set T} {a b : S ≃ₜ T}

namespace Thurston

theorem EssentialCurve.image (h : EssentialCurve P C) (a : S ≃ₜ T) (pa : a '' P = Q) :
    EssentialCurve Q (a '' C) := by
  subst Q
  obtain ⟨⟨e⟩, dis, side⟩ := h
  refine ⟨⟨(a.image C).symm.trans e⟩, Set.disjoint_image_of_injective a.injective dis, ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := a.surjective y
  have hx : x ∉ C := fun h => hy (Set.mem_image_of_mem _ h)
  obtain ⟨u, hu, v, hv, ne, cu, cv⟩ := side x hx
  rw [← a.image_compl, ← a.image_connectedComponentIn (show x ∈ Cᶜ from hx)]
  exact ⟨a u, mem_image_of_mem _ hu, a v, mem_image_of_mem _ hv, fun e => ne (a.injective e),
    mem_image_of_mem _ cu, mem_image_of_mem _ cv⟩

theorem CurveIsotopic.image (h : CurveIsotopic P C D) (a : S ≃ₜ T) (pa : a '' P = Q) :
    CurveIsotopic Q (a '' C) (a '' D) := by
  obtain ⟨u, hu, rfl⟩ := h
  let v := a.symm.trans (u.trans a)
  have iso := (hu.postcomp a).precompMarking a pa
  have left : (a.toContinuousMap.comp (Homeomorph.refl S).toContinuousMap).comp
      a.symm.toContinuousMap = (Homeomorph.refl T).toContinuousMap := by
    ext x
    exact a.apply_symm_apply x
  rw [left] at iso
  refine ⟨v, iso, ?_⟩
  rw [Set.image_image, Set.image_image]
  apply Set.image_congr
  intro x _
  change a (u (a.symm (a x))) = _
  rw [a.symm_apply_apply]

/-- The same isotopy class is transported using either marking. -/
theorem CurveIsotopic.change_marking
    (iso : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap P) (pa : a '' P = Q)
    (C : Set S) : CurveIsotopic Q (b '' C) (a '' C) := by
  have hi := iso.precompMarking b (iso.image_marking pa)
  have left : b.toContinuousMap.comp b.symm.toContinuousMap = (Homeomorph.refl T).toContinuousMap :=
    by ext y; exact b.apply_symm_apply y
  rw [left] at hi
  refine ⟨b.symm.trans a, hi, ?_⟩
  rw [Set.image_image]
  apply Set.image_congr
  intro x _
  change a (b.symm (b x)) = _
  rw [b.symm_apply_apply]

theorem CurveIsotopic.image_iff (a : S ≃ₜ T) (pa : a '' P = Q) :
    CurveIsotopic Q (a '' C) (a '' D) ↔ CurveIsotopic P C D := by
  refine ⟨fun h => ?_, fun h => h.image a pa⟩
  have inv : a.symm '' Q = P := by rw [← pa, a.image_symm, preimage_image_eq _ a.injective]
  have k := h.image a.symm inv
  rwa [a.image_symm, preimage_image_eq _ a.injective, preimage_image_eq _ a.injective] at k

theorem CurveIsotopic.image_iff_of_isotopy (pa : a '' P = Q)
    (iso : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap P) :
    CurveIsotopic Q (b '' C) (a '' D) ↔ CurveIsotopic P C D := by
  have k := CurveIsotopic.change_marking iso pa C
  rw [← CurveIsotopic.image_iff (C := C) (D := D) a pa]
  exact ⟨fun h => k.symm.trans h, k.trans⟩

/-- Transport all target curves with one marking, preserving their indices. -/
def Multicurve.transport {n : ℕ} (Γ : Multicurve P n) (a : S ≃ₜ T) (pa : a '' P = Q) :
    Multicurve Q n where
  nonempty := Γ.nonempty
  curve i := a '' Γ.curve i
  essential i := (Γ.essential i).image a pa
  disjoint i j h := Set.disjoint_image_of_injective a.injective (Γ.disjoint i j h)
  distinct i j h := mt (CurveIsotopic.image_iff a pa).mp (Γ.distinct i j h)

variable [ChartedSpace Plane S] [ChartedSpace Plane T]
  {F : ThurstonMap S} {G : ThurstonMap T} {n : ℕ}

namespace ThurstonMap

theorem inverse_square (sq : ∀ x, G.f (b x) = a (F.f x)) (y : T) :
    F.f (b.symm y) = a.symm (G.f y) := by
  apply a.injective
  rw [a.apply_symm_apply, ← sq, b.apply_symm_apply]

theorem inverse_image_square (sq : ∀ x, G.f (b x) = a (F.f x)) (A : Set S) :
    b '' (F.f ⁻¹' A) = G.f ⁻¹' (a '' A) := by
  ext y
  obtain ⟨x, rfl⟩ := b.surjective y
  rw [b.injective.mem_set_image, Set.mem_preimage, Set.mem_preimage, sq, a.injective.mem_set_image]

/-- Transport one component with the source marking. -/
theorem transport_component (pb : b '' F.P = G.P) (sq : ∀ x, G.f (b x) = a (F.f x))
    (h : EssentialLift F C D) : EssentialLift G (a '' C) (b '' D) := by
  obtain ⟨⟨x, hx, rfl⟩, hd⟩ := h
  refine ⟨⟨b x, ?_, ?_⟩, hd.image b pb⟩
  · rw [← inverse_image_square sq C]
    exact Set.mem_image_of_mem _ hx
  · rw [b.image_connectedComponentIn hx, inverse_image_square sq]

theorem transport_component_iff (pb : b '' F.P = G.P) (sq : ∀ x, G.f (b x) = a (F.f x)) :
    EssentialLift G (a '' C) (b '' D) ↔ EssentialLift F C D := by
  refine ⟨fun h => ?_, transport_component pb sq⟩
  have pi : b.symm '' G.P = F.P := by rw [← pb, b.image_symm, preimage_image_eq _ b.injective]
  have k := transport_component pi (inverse_square sq) h
  rwa [a.image_symm, b.image_symm, preimage_image_eq _ a.injective,
    preimage_image_eq _ b.injective] at k

/-- Corresponding components have the same degree, measured on matching fibers. -/
theorem transport_fiber_card (sq : ∀ x, G.f (b x) = a (F.f x)) (D : Set S) (y : S) :
    (D ∩ F.f ⁻¹' {y}).ncard = ((b '' D) ∩ G.f ⁻¹' {a y}).ncard := by
  rw [← Set.ncard_image_of_injective (D ∩ F.f ⁻¹' {y}) b.injective,
    Set.image_inter b.injective, inverse_image_square sq, Set.image_singleton]

end ThurstonMap

open ThurstonMap

theorem Multicurve.IsStable.transport {Γ : Multicurve F.P n} (h : Γ.IsStable)
    (pa : a '' F.P = G.P) (iso : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P)
    (sq : ∀ x, G.f (b x) = a (F.f x)) : (Γ.transport a pa).IsStable := by
  intro j E hE
  let D := b.symm '' E
  have e : b '' D = E := by unfold D; rw [Set.image_image]; simp
  change EssentialLift G (a '' Γ.curve j) E at hE
  rw [← e] at hE
  have hD := (transport_component_iff (iso.image_marking pa) sq).mp hE
  obtain ⟨i, hi⟩ := h j D hD
  refine ⟨i, ?_⟩
  rw [← e]
  exact (CurveIsotopic.image_iff_of_isotopy pa iso).mpr hi

variable [T2Space T] [CompactSpace T]

/-- Every stable multicurve on the first marked sphere gives a stable
multicurve on the second sphere with exactly the same matrix. -/
theorem StableMulticurve.exists_transport (Γ : StableMulticurve F n)
    (pa : a '' F.P = G.P) (iso : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P)
    (sq : ∀ x, G.f (b x) = a (F.f x)) :
    ∃ Δ : StableMulticurve G n, (∀ j, Δ.curve j = a '' Γ.curve j) ∧ Γ.matrix = Δ.matrix := by
  classical
  let Δ := (Γ.toMulticurve.transport a pa).bundle (Γ.isStable.transport pa iso sq)
  refine ⟨Δ, fun _ => rfl, ?_⟩
  have eq (i) : Δ.curve i = a '' Γ.curve i := rfl
  ext i j
  have mem (D : Set S) : D ∈ Γ.lifts j ↔ b '' D ∈ Δ.lifts j := by
    rw [Γ.mem_lifts, Δ.mem_lifts, eq, transport_component_iff (iso.image_marking pa) sq]
  have good (D : Set S) : CurveIsotopic F.P D (Γ.curve i) ↔
      CurveIsotopic G.P (b '' D) (Δ.curve i) := by
    rw [eq, CurveIsotopic.image_iff_of_isotopy pa iso]
  unfold matrix
  apply Finset.sum_bij (fun D _ => b '' D)
  · intro D hd
    rw [Finset.mem_filter, ← mem, ← good]
    exact Finset.mem_filter.mp hd
  · exact fun _ _ _ _ e => b.injective.image_injective e
  · intro E he
    have e : b '' (b.symm '' E) = E := by rw [Set.image_image]; simp
    refine ⟨b.symm '' E, ?_, e⟩
    rw [Finset.mem_filter, mem, good, e]
    exact Finset.mem_filter.mp he
  · intro D h
    have hd := (Finset.mem_filter.mp h).1
    obtain ⟨e⟩ := (Γ.essential j).1
    let y := e.symm 1
    have hy : a y.val ∈ Δ.curve j := by rw [eq]; exact mem_image_of_mem _ y.property
    have deg : Γ.degree j D = Δ.degree j (b '' D) :=
      (Γ.fiber_card j D hd y.val y.property).symm.trans
        ((transport_fiber_card sq D y.val).trans
          (Δ.fiber_card j (b '' D) ((mem D).mp hd) (a y.val) hy))
    rw [deg]

theorem HasObstruction.transport (h : HasObstruction F) (pa : a '' F.P = G.P)
    (iso : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P)
    (sq : ∀ x, G.f (b x) = a (F.f x)) : HasObstruction G := by
  obtain ⟨n, Γ, hr⟩ := h
  obtain ⟨Δ, _, eq⟩ := Γ.exists_transport pa iso sq
  refine ⟨n, Δ, ?_⟩
  unfold StableMulticurve.radius at hr ⊢
  rwa [← eq]

/-- Existence of a Thurston obstruction is invariant under a commuting
square with markings isotopic relative to the postcritical set. -/
theorem ThurstonMap.obstruction_invariant {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    [T2Space S] [T2Space T] [CompactSpace S] [CompactSpace T]
    [ChartedSpace Plane S] [ChartedSpace Plane T] (F : ThurstonMap S) (G : ThurstonMap T)
    (a b : S ≃ₜ T) (pa : a '' F.P = G.P)
    (iso : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P)
    (sq : ∀ x, G.f (b x) = a (F.f x)) :
    HasObstruction F ↔ HasObstruction G := by
  have pi : a.symm '' G.P = F.P := by rw [← pa, a.image_symm, preimage_image_eq _ a.injective]
  exact ⟨fun h => h.transport pa iso sq,
    fun h => h.transport pi (iso.inverse_marking pa) (inverse_square sq)⟩

end Thurston
