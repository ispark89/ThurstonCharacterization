/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Obstruction
public import TeichmullerSpace.Lift
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-! # Constructing the essential inverse images of a multicurve

Over a curve avoiding the postcritical set, a lift starting on a specified
component stays on that component. Transport along paths therefore compares
the fibers of the component, and one fiber detects every component.
-/

open Surface Set

namespace Thurston

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [T2Space S] [CompactSpace S] {F : ThurstonMap S} {C D : Set S} {n : ℕ}

namespace EssentialCurve

/-- Lifting a path gives an injection between two fibers of a component.
Injectivity follows from uniqueness of two lifts agreeing at their endpoint. -/
private theorem fiber_le (hC : EssentialCurve F.P C) (x : S)
    {y z : S} (hy : y ∈ C) (hz : z ∈ C) :
    (connectedComponentIn (F.f ⁻¹' C) x ∩ F.f ⁻¹' {y}).ncard ≤
      (connectedComponentIn (F.f ⁻¹' C) x ∩ F.f ⁻¹' {z}).ncard := by
  obtain ⟨e⟩ := hC.1
  let : PathConnectedSpace ↥C := e.symm.pathConnectedSpace
  have sub : C ⊆ F.Pᶜ := fun _ h => Set.disjoint_left.mp hC.2.1 h
  have cov := (F.covering_off_P.mono sub).isCoveringMap_restrictPreimage
  let E := F.f ⁻¹' C
  let D := connectedComponentIn E x
  let A := D ∩ F.f ⁻¹' {y}
  let B := D ∩ F.f ⁻¹' {z}
  let γ := PathConnectedSpace.somePath (⟨y, hy⟩ : ↥C) ⟨z, hz⟩
  let i : ↥A → ↥E := fun a => ⟨a.val, connectedComponentIn_subset E x a.property.1⟩
  have start (a : ↥A) : γ.toContinuousMap 0 = C.restrictPreimage F.f (i a) :=
    γ.source.trans (Subtype.ext (show F.f a.val = y from a.property.2).symm)
  let L (a : ↥A) := cov.liftPath γ.toContinuousMap (i a) (start a)
  have first (a : ↥A) : L a 0 = i a := cov.liftPath_zero _ _ _
  have lifts (a : ↥A) : C.restrictPreimage F.f ∘ L a = γ :=
    cov.liftPath_lifts _ _ _
  have stays (a : ↥A) : (L a 1).val ∈ D := by
    have p : IsPreconnected (Set.range fun t => (L a t).val) :=
      isPreconnected_range (continuous_subtypeVal.comp (L a).continuous)
    have origin : a.val ∈ Set.range (fun t => (L a t).val) :=
      ⟨0, congrArg Subtype.val (first a)⟩
    have inside : (Set.range fun t => (L a t).val) ⊆ E := by
      rintro _ ⟨t, rfl⟩
      exact (L a t).property
    have eq : D = connectedComponentIn E a.val := connectedComponentIn_eq a.property.1
    rw [eq]
    exact p.subset_connectedComponentIn origin inside ⟨1, rfl⟩
  let j : ↥A → ↥B := fun a =>
    ⟨(L a 1).val, stays a, congrArg Subtype.val ((congrFun (lifts a) 1).trans γ.target)⟩
  let : Finite ↥B := ((F.fiber_finite z).inter_of_right D).to_subtype
  apply Nat.card_le_card_of_injective j
  intro a b h
  have eq : (L a : unitInterval → ↥E) = L b :=
    cov.eq_of_comp_eq (L a).continuous (L b).continuous
      ((lifts a).trans (lifts b).symm) 1 (Subtype.ext (congrArg (fun u : ↥B => u.val) h))
  exact Subtype.ext (congrArg (fun u : ↥E => u.val)
    ((first a).symm.trans ((congrFun eq 0).trans (first b))))

/-- The number of sheets is constant on a component of the inverse image. -/
theorem component_fiber_eq (hC : EssentialCurve F.P C) (x : S)
    {y z : S} (hy : y ∈ C) (hz : z ∈ C) :
    (connectedComponentIn (F.f ⁻¹' C) x ∩ F.f ⁻¹' {y}).ncard =
      (connectedComponentIn (F.f ⁻¹' C) x ∩ F.f ⁻¹' {z}).ncard :=
  le_antisymm (hC.fiber_le x hy hz) (hC.fiber_le x hz hy)

/-- Every component meets every fiber over the curve. -/
theorem component_fiber_pos (hC : EssentialCurve F.P C)
    {x : S} (hx : x ∈ F.f ⁻¹' C) {y : S} (hy : y ∈ C) :
    0 < (connectedComponentIn (F.f ⁻¹' C) x ∩ F.f ⁻¹' {y}).ncard := by
  rw [hC.component_fiber_eq x hy (show F.f x ∈ C from hx)]
  exact (Set.ncard_pos ((F.fiber_finite _).inter_of_right _)).mpr
    ⟨x, mem_connectedComponentIn hx, rfl⟩

/-- One fiber enumerates all components, before the essentiality test. -/
theorem components_eq_image (hC : EssentialCurve F.P C) {y : S} (hy : y ∈ C) :
    {D | ∃ x ∈ F.f ⁻¹' C, connectedComponentIn (F.f ⁻¹' C) x = D} =
      connectedComponentIn (F.f ⁻¹' C) '' (F.f ⁻¹' {y}) := by
  ext D
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, h⟩ := (Set.ncard_pos ((F.fiber_finite y).inter_of_right _)).mp
      (hC.component_fiber_pos hx hy)
    exact ⟨a, h, (connectedComponentIn_eq ha).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, show F.f x ∈ C by rwa [show F.f x = y from hx], rfl⟩

/-- All components are enumerated by a finite fiber of the full cover. -/
theorem finite_components (hC : EssentialCurve F.P C) :
    {D | ∃ x ∈ F.f ⁻¹' C, connectedComponentIn (F.f ⁻¹' C) x = D}.Finite := by
  obtain ⟨e⟩ := hC.1
  rw [hC.components_eq_image (e.symm 1).property]
  exact (F.fiber_finite _).image _

/-- Before dropping inessential lifts, the degrees of all components sum
to the degree of F. -/
theorem sum_component_degrees (hC : EssentialCurve F.P C) {y : S} (hy : y ∈ C) :
    ∑ D ∈ hC.finite_components.toFinset, (D ∩ F.f ⁻¹' {y}).ncard = F.degree := by
  classical
  let E := F.f ⁻¹' C
  let t := (F.fiber_finite y).toFinset
  have inside (x : S) (hx : x ∈ t) : x ∈ E := by
    have e : F.f x = y := (F.fiber_finite y).mem_toFinset.mp hx
    exact show F.f x ∈ C by rwa [e]
  have maps : MapsTo (connectedComponentIn E) (↑t : Set S) ↑hC.finite_components.toFinset :=
    fun x hx => hC.finite_components.mem_toFinset.mpr ⟨x, inside x hx, rfl⟩
  have hc : t.card = F.degree := (Set.ncard_eq_toFinset_card _ (F.fiber_finite y)).symm.trans
    (F.card_fiber_off_P (Set.disjoint_left.mp hC.2.1 hy))
  rw [← hc, Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_congr rfl
  intro D hd
  obtain ⟨x, _, rfl⟩ := hC.finite_components.mem_toFinset.mp hd
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext z
  rw [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨(F.fiber_finite y).mem_toFinset.mpr h, (connectedComponentIn_eq hz).symm⟩
  · rintro ⟨hz, h⟩
    refine ⟨?_, (F.fiber_finite y).mem_toFinset.mp hz⟩
    change z ∈ connectedComponentIn E x
    rw [← h]
    exact mem_connectedComponentIn (inside z hz)

/-- The relevant components form a finite set. -/
theorem finite_lifts (hC : EssentialCurve F.P C) :
    {D | EssentialLift F C D}.Finite := by
  obtain ⟨e⟩ := hC.1
  have incl : {D | EssentialLift F C D} ⊆
      {D | ∃ x ∈ F.f ⁻¹' C, connectedComponentIn (F.f ⁻¹' C) x = D} :=
    fun _ h => h.1
  rw [hC.components_eq_image (e.symm 1).property] at incl
  exact ((F.fiber_finite _).image _).subset incl

end EssentialCurve

namespace Multicurve

/-- The topological stability condition alone. It requires no degree function,
choice of a point on each curve, or enumeration of components. -/
def IsStable (Γ : Multicurve F.P n) : Prop :=
  ∀ j D, EssentialLift F (Γ.curve j) D → ∃ i, CurveIsotopic F.P D (Γ.curve i)

/-- Bundle a stable multicurve using the actual inverse images and the number
of sheets over a point of each curve. The number is independent of the point. -/
noncomputable def bundle (Γ : Multicurve F.P n) (h : Γ.IsStable) :
    StableMulticurve F n := by
  let y (j : Fin n) : ↥(Γ.curve j) := (Γ.essential j).1.some.symm 1
  let fin (j : Fin n) := (Γ.essential j).finite_lifts
  refine
    { toMulticurve := Γ
      lifts := fun j => (fin j).toFinset
      mem_lifts := fun j _ => (fin j).mem_toFinset
      stable := fun j D hD => h j D ((fin j).mem_toFinset.mp hD)
      degree := fun j D => (D ∩ F.f ⁻¹' {(y j).val}).ncard
      degree_pos := ?_
      fiber_card := ?_ }
  · intro j D hD
    obtain ⟨x, hx, rfl⟩ := ((fin j).mem_toFinset.mp hD).1
    exact (Γ.essential j).component_fiber_pos hx (y j).property
  · intro j D hD z hz
    obtain ⟨x, _, rfl⟩ := ((fin j).mem_toFinset.mp hD).1
    exact (Γ.essential j).component_fiber_eq x hz (y j).property

@[simp] theorem bundle_toMulticurve (Γ : Multicurve F.P n) (h : Γ.IsStable) :
    (Γ.bundle h).toMulticurve = Γ := rfl

end Multicurve

namespace StableMulticurve

variable (Γ : StableMulticurve F n)

omit [T2Space S] [CompactSpace S] in
theorem isStable : Γ.toMulticurve.IsStable :=
  fun j D hD => Γ.stable j D ((Γ.mem_lifts j D).mpr hD)

omit [T2Space S] [CompactSpace S] in
/-- Neither the enumeration nor the values of the degree outside the lifted
components affect the Thurston matrix. -/
theorem matrix_eq_of_same_multicurve (Δ : StableMulticurve F n)
    (h : Γ.toMulticurve = Δ.toMulticurve) : Γ.matrix = Δ.matrix := by
  classical
  have curves (i : Fin n) : Γ.curve i = Δ.curve i :=
    congrArg (fun A : Multicurve F.P n => A.curve i) h
  ext i j
  have lifts : Γ.lifts j = Δ.lifts j := by
    ext D
    rw [Γ.mem_lifts, Δ.mem_lifts, curves]
  unfold matrix
  rw [lifts, curves]
  apply Finset.sum_congr rfl
  intro D hD
  have d := (Finset.mem_filter.mp hD).1
  obtain ⟨e⟩ := (Γ.essential j).1
  let y := e.symm 1
  have eq : Γ.degree j D = Δ.degree j D :=
    (Γ.fiber_card j D (lifts.symm ▸ d) y.val y.property).symm.trans
      (Δ.fiber_card j D d y.val ((curves j) ▸ y.property))
  rw [eq]

@[simp] theorem matrix_bundle : (Γ.toMulticurve.bundle Γ.isStable).matrix = Γ.matrix :=
  matrix_eq_of_same_multicurve _ _ rfl

@[simp] theorem radius_bundle : (Γ.toMulticurve.bundle Γ.isStable).radius = Γ.radius := by
  unfold radius
  rw [matrix_bundle]

end StableMulticurve

/-- Express obstruction directly in terms of a topologically stable multicurve.
All finite component and degree data are supplied by the covering theorem. -/
theorem ThurstonMap.hasObstruction_iff_stable (F : ThurstonMap S) :
    HasObstruction F ↔ ∃ (n : ℕ) (Γ : Multicurve F.P n) (h : Γ.IsStable),
      1 ≤ (Γ.bundle h).radius := by
  constructor
  · rintro ⟨n, Γ, h⟩
    exact ⟨n, Γ.toMulticurve, Γ.isStable, by rwa [Γ.radius_bundle]⟩
  · rintro ⟨n, Γ, hs, h⟩
    exact ⟨n, Γ.bundle hs, h⟩

/-- This is the separation input from the Jordan curve theorem. Two distinct
complement components suffice, with no assumption on their topology. -/
def CircleSeparation {X : Type} [TopologicalSpace X] (P : Set X) : Prop :=
  ∀ C : Set X, Nonempty (↥C ≃ₜ Circle) → Disjoint C P →
    ∃ x ∉ C, ∃ y ∉ C, y ∉ connectedComponentIn Cᶜ x

/-- Each of two distinct complementary components contains two distinct
marked points, so an essential separating curve requires four marks. -/
theorem EssentialCurve.four_le_of_separation {X : Type} [TopologicalSpace X]
    {P A : Set X} (h : EssentialCurve P A) (fin : P.Finite) (sep : CircleSeparation P) :
    4 ≤ P.ncard := by
  obtain ⟨x, hx, y, hy, hxy⟩ := sep A h.1 h.2.1
  obtain ⟨a, ha, b, hb, ab, ca, cb⟩ := h.2.2 x hx
  obtain ⟨c, hc, d, hd, cd, cc, ce⟩ := h.2.2 y hy
  have left : ({a, b} : Set X) ⊆ connectedComponentIn Aᶜ x :=
    insert_subset ca (singleton_subset_iff.mpr cb)
  have right : ({c, d} : Set X) ⊆ connectedComponentIn Aᶜ y :=
    insert_subset cc (singleton_subset_iff.mpr ce)
  have dis : Disjoint ({a, b} : Set X) {c, d} := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    apply hxy
    rw [(connectedComponentIn_eq (left hz)).trans (connectedComponentIn_eq (right hz')).symm]
    exact mem_connectedComponentIn hy
  have incl : ({a, b} ∪ {c, d} : Set X) ⊆ P :=
    union_subset (insert_subset ha (singleton_subset_iff.mpr hb))
      (insert_subset hc (singleton_subset_iff.mpr hd))
  have le := Set.ncard_le_ncard incl fin
  rw [Set.ncard_union_eq dis, Set.ncard_pair ab, Set.ncard_pair cd] at le
  exact le

omit [T2Space S] [CompactSpace S] in
theorem ThurstonMap.noObstruction_of_atMostThree (F : ThurstonMap S)
    (hc : F.P.ncard ≤ 3) (sep : CircleSeparation F.P) : ¬ HasObstruction F := by
  rintro ⟨n, Γ, _⟩
  have lower := (Γ.essential ⟨0, Γ.nonempty⟩).four_le_of_separation F.pcf sep
  exact (by decide : ¬ (4 : ℕ) ≤ 3) (lower.trans hc)

end Thurston
