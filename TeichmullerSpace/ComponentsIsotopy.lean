/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Components
public import TeichmullerSpace.Isotopy

@[expose] public section

/-! # Isotopy invariance of the Thurston matrix

Changing the representative of a target curve by an isotopy rel P lifts to
an isotopy of its entire inverse image. This pairs the essential components
before taking isotopy classes and preserves their covering degrees.
-/

open Surface Set
namespace Thurston
variable {S : Type} [TopologicalSpace S] {P C D E : Set S}

namespace CurveIsotopic

theorem refl (P C : Set S) : CurveIsotopic P C C :=
  ⟨Homeomorph.refl S, ⟨ContinuousMap.HomotopyRel.refl _ _,
    fun _ => (Homeomorph.refl S).isHomeomorph⟩, Set.image_id _⟩

theorem symm (h : CurveIsotopic P C D) : CurveIsotopic P D C := by
  obtain ⟨u, hi, rfl⟩ := h
  have eq : u.symm.toContinuousMap.comp u.toContinuousMap = (Homeomorph.refl S).toContinuousMap := by
    ext x
    exact u.symm_apply_apply x
  have inv := hi.postcomp u.symm
  rw [eq] at inv
  obtain ⟨H, hH⟩ := inv
  refine ⟨u.symm, ⟨H.symm, fun t => hH (unitInterval.symm t)⟩, ?_⟩
  rw [u.image_symm, Set.preimage_image_eq _ u.injective]

theorem trans (h : CurveIsotopic P C D) (k : CurveIsotopic P D E) :
    CurveIsotopic P C E := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := k
  exact ⟨u.trans v, hv.trans (hu.postcomp v), Set.image_comp v u C⟩

/-- Essentiality depends only on the ambient isotopy class rel P. -/
theorem essential (h : CurveIsotopic P C D) (hc : EssentialCurve P C) :
    EssentialCurve P D := by
  obtain ⟨u, ⟨H, _⟩, rfl⟩ := h
  have fix (p : S) (hp : p ∈ P) : u p = p := (H.apply_one p).symm.trans (H.eq_fst 1 hp)
  obtain ⟨⟨e⟩, dis, side⟩ := hc
  refine ⟨⟨(u.image C).symm.trans e⟩, Set.disjoint_left.mpr ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ h
    have eq : u x = x := u.injective (fix _ h)
    exact Set.disjoint_left.mp dis hx (eq ▸ h)
  · intro y hy
    obtain ⟨x, rfl⟩ := u.surjective y
    have hx : x ∉ C := fun h => hy (Set.mem_image_of_mem _ h)
    obtain ⟨a, ha, b, hb, ne, ca, cb⟩ := side x hx
    have same (p : S) (hp : p ∈ P) (hc : p ∈ connectedComponentIn Cᶜ x) :
        p ∈ connectedComponentIn (u '' C)ᶜ (u x) := by
      rw [← u.image_compl, ← u.image_connectedComponentIn (show x ∈ Cᶜ from hx)]
      exact ⟨p, hc, fix p hp⟩
    exact ⟨a, ha, b, hb, ne, same a ha ca, same b hb cb⟩

end CurveIsotopic

variable [ChartedSpace Plane S] {F : ThurstonMap S} {n : ℕ}

/-- A commuting square transports an inverse image setwise. -/
private theorem transport_preimage {u v : S ≃ₜ S} (he : ∀ x, F.f (v x) = u (F.f x))
    (A : Set S) : v '' (F.f ⁻¹' A) = F.f ⁻¹' (u '' A) := by
  ext y
  obtain ⟨x, rfl⟩ := v.surjective y
  rw [v.injective.mem_set_image, Set.mem_preimage, Set.mem_preimage, he, u.injective.mem_set_image]

private theorem transport_lift {u v : S ≃ₜ S} (he : ∀ x, F.f (v x) = u (F.f x))
    (hi : ∀ A, CurveIsotopic F.P A (v '' A)) (h : EssentialLift F C D) :
    EssentialLift F (u '' C) (v '' D) := by
  obtain ⟨⟨x, hx, rfl⟩, hd⟩ := h
  refine ⟨⟨v x, ?_, ?_⟩, (hi _).essential hd⟩
  · rw [← transport_preimage he C]
    exact Set.mem_image_of_mem _ hx
  · rw [v.image_connectedComponentIn hx, transport_preimage he C]

variable [T2Space S] [CompactSpace S]

/-- An isotopy of one target curve gives a single matching of all its
essential lifts with the new lifts, preserving their isotopy classes
and identifying the fibers above corresponding points. -/
theorem CurveIsotopic.lift_components (h : CurveIsotopic F.P C E) :
    ∃ (u v : S ≃ₜ S), u '' C = E ∧
      (∀ D, CurveIsotopic F.P D (v '' D)) ∧
      (∀ D, EssentialLift F C D ↔ EssentialLift F E (v '' D)) ∧
      ∀ (D : Set S) (y : S), (D ∩ F.f ⁻¹' {y}).ncard =
        ((v '' D) ∩ F.f ⁻¹' {u y}).ncard := by
  obtain ⟨u, ⟨H, hH⟩, rfl⟩ := h
  obtain ⟨v, ⟨K, hK⟩, he⟩ :=
    F.liftsIsotopies u ⟨H.symm, fun t => hH (unitInterval.symm t)⟩
  have hi (A : Set S) : CurveIsotopic F.P A (v '' A) :=
    ⟨v, ⟨K.symm, fun t => hK (unitInterval.symm t)⟩, rfl⟩
  refine ⟨u, v, rfl, hi, ?_, ?_⟩
  · intro D
    refine ⟨transport_lift he hi, ?_⟩
    intro hd
    have inv (x : S) : F.f (v.symm x) = u.symm (F.f x) := by
      apply u.injective
      rw [u.apply_symm_apply, ← he, v.apply_symm_apply]
    have inviso (A : Set S) : CurveIsotopic F.P A (v.symm '' A) := by
      have hh := (hi (v.symm '' A)).symm
      rw [Set.image_image] at hh
      simpa using hh
    have t := transport_lift inv inviso hd
    rwa [u.image_symm, v.image_symm, Set.preimage_image_eq _ u.injective,
      Set.preimage_image_eq _ v.injective] at t
  · intro D y
    rw [← Set.ncard_image_of_injective (D ∩ F.f ⁻¹' {y}) v.injective,
      Set.image_inter v.injective, transport_preimage he, Set.image_singleton]


/-- Stability is independent of all choices of curve representatives. -/
theorem Multicurve.IsStable.of_isotopic {Γ Δ : Multicurve F.P n} (h : Γ.IsStable)
    (iso : ∀ i, CurveIsotopic F.P (Γ.curve i) (Δ.curve i)) : Δ.IsStable := by
  intro j D hD
  obtain ⟨_, v, _, hv, lift, _⟩ := (iso j).symm.lift_components
  obtain ⟨i, hi⟩ := h j (v '' D) ((lift D).mp hD)
  exact ⟨i, (hv D).trans (hi.trans (iso i))⟩

namespace StableMulticurve
variable (Γ Δ : StableMulticurve F n)

/-- Parallel components are matched separately. The resulting degree-weighted
sums depend only on the isotopy classes of the input curves. -/
theorem matrix_eq_of_isotopic (iso : ∀ i, CurveIsotopic F.P (Γ.curve i) (Δ.curve i)) :
    Γ.matrix = Δ.matrix := by
  classical
  ext i j
  obtain ⟨u, v, hu, hv, lift, card⟩ := (iso j).lift_components
  have mem (D : Set S) : D ∈ Γ.lifts j ↔ v '' D ∈ Δ.lifts j := by
    rw [Γ.mem_lifts, Δ.mem_lifts, lift D]
  have good (D : Set S) : CurveIsotopic F.P D (Γ.curve i) ↔
      CurveIsotopic F.P (v '' D) (Δ.curve i) :=
    ⟨fun h => (hv D).symm.trans (h.trans (iso i)), fun h => (hv D).trans (h.trans (iso i).symm)⟩
  unfold matrix
  apply Finset.sum_bij (fun D _ => v '' D)
  · intro D hd
    rw [Finset.mem_filter, ← mem, ← good]
    exact Finset.mem_filter.mp hd
  · exact fun _ _ _ _ e => v.injective.image_injective e
  · intro E he
    have e : v '' (v.symm '' E) = E := by rw [Set.image_image]; simp
    refine ⟨v.symm '' E, ?_, e⟩
    rw [Finset.mem_filter, mem, good, e]
    exact Finset.mem_filter.mp he
  · intro D h
    have hd := (Finset.mem_filter.mp h).1
    obtain ⟨e⟩ := (Γ.essential j).1
    let y := e.symm 1
    have hy : u y.val ∈ Δ.curve j := hu ▸ Set.mem_image_of_mem u y.property
    have deg : Γ.degree j D = Δ.degree j (v '' D) :=
      (Γ.fiber_card j D hd y.val y.property).symm.trans
        ((card D y.val).trans (Δ.fiber_card j (v '' D) ((mem D).mp hd) (u y.val) hy))
    rw [deg]

theorem radius_eq_of_isotopic (iso : ∀ i, CurveIsotopic F.P (Γ.curve i) (Δ.curve i)) :
    Γ.radius = Δ.radius := by
  unfold radius
  rw [Γ.matrix_eq_of_isotopic Δ iso]

omit [T2Space S] [CompactSpace S] in
/-- A lift has exactly one target class by pairwise nonisotopy of the
multicurve. Summing the column therefore counts every essential lift once. -/
theorem column_sum (Γ : StableMulticurve F n) (j : Fin n) :
    ∑ i, Γ.matrix i j = ∑ D ∈ Γ.lifts j, (1 : ℝ) / Γ.degree j D := by
  classical
  let i₀ : Fin n := ⟨0, Γ.nonempty⟩
  let index (D : Set S) := if hd : D ∈ Γ.lifts j then (Γ.stable j D hd).choose else i₀
  have eq (D : Set S) (hd : D ∈ Γ.lifts j) : CurveIsotopic F.P D (Γ.curve (index D)) := by
    rw [show index D = (Γ.stable j D hd).choose from dite_eq_left hd]
    exact (Γ.stable j D hd).choose_spec
  rw [← Finset.sum_fiberwise (Γ.lifts j) index]
  apply Finset.sum_congr rfl
  intro i _
  unfold matrix
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext D
  rw [Finset.mem_filter, Finset.mem_filter]
  exact and_congr_right fun hd =>
    ⟨fun h => by_contra fun ne => Γ.distinct _ _ ne ((eq D hd).symm.trans h),
      fun he => he ▸ eq D hd⟩

end StableMulticurve
end Thurston
