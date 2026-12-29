/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Foundations.RiemannSurfaces.Ramification

@[expose] public section

/-!
# Douady–Hubbard §1 (pp. 263–266)

Use the v3 definitions of a Thurston map, orbifold, equivalence, multicurve,
stability and matrix. A column counts *components*, even when two are isotopic.
Positive iteration is used because a degree-one identity is outside
`ThurstonMap`. Theorem 1 is assembled in the final module.
-/

open Surface Thurston
namespace Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]

open Set in
/-- Count the inverse image of a finite set with multiplicity. -/
theorem count_over_set (F : ThurstonMap S) {Z : Set S} (hz : Z.Finite)
    (ha : (F.f ⁻¹' Z).Finite) :
    (F.f ⁻¹' Z).ncard + ∑ x ∈ ha.toFinset, (F.localDegree x - 1) =
      F.degree * Z.ncard := by
  classical
  have hm : ∀ x ∈ ha.toFinset, F.f x ∈ hz.toFinset := fun _ hx =>
    hz.mem_toFinset.mpr (ha.mem_toFinset.mp hx)
  calc
    _ = ∑ x ∈ ha.toFinset, F.localDegree x := by
      have card : (F.f ⁻¹' Z).ncard = ∑ _ ∈ ha.toFinset, (1 : ℕ) := by
        simp [ncard_eq_toFinset_card _ ha]
      rw [card, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      have := (F.model x).1
      omega
    _ = ∑ y ∈ hz.toFinset, ∑ x ∈ ha.toFinset with F.f x = y, F.localDegree x :=
      (Finset.sum_fiberwise_of_maps_to hm F.localDegree).symm
    _ = ∑ _ ∈ hz.toFinset, F.degree := by
      apply Finset.sum_congr rfl
      intro y hy
      have eq : {x ∈ ha.toFinset | F.f x = y} = (F.fiber_finite y).toFinset := by
        ext x
        simp only [Finset.mem_filter, Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
        exact and_iff_right_of_imp fun e => e.symm ▸ hz.mem_toFinset.mp hy
      rw [eq, F.degree_formula]
    _ = _ := by simp [ncard_eq_toFinset_card _ hz, mul_comm]

/-- Sum the local degrees by fibers before removing the ramification. -/
theorem preimage_count (F : ThurstonMap S) :
    (F.f ⁻¹' F.P).ncard + 2 * (F.degree - 1) = F.P.ncard * F.degree := by
  rw [← External.riemann_hurwitz, Nat.mul_comm F.P.ncard]
  exact count_over_set F (show F.P.Finite from F.pcf) F.preimage_finite

/-- For at least three marks every pullback forgets at least one puncture.
This is the strictness hypothesis in the Schwarz–Pick comparison. -/
theorem strict_preimage (F : ThurstonMap S) (hp : 3 ≤ F.P.ncard) : F.P ⊂ F.f ⁻¹' F.P := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨F.P_subset_preimage, fun he => ?_⟩
  have h := preimage_count F
  rw [← he] at h
  have hd := F.degree_ge_two
  have pos := Nat.mul_pos (show 0 < F.P.ncard - 2 by omega) (show 0 < F.degree - 1 by omega)
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_one] at pos
  omega

/-- Every point is covered, by the degree formula of v3. -/
theorem map_onto (F : ThurstonMap S) : Function.Surjective F.f := by
  intro y
  by_contra h
  have e : (F.fiber_finite y).toFinset = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    exact h ⟨x, (Set.Finite.mem_toFinset _).mp hx⟩
  have d := F.degree_formula y
  rw [e, Finset.sum_empty] at d
  have := F.degree_ge_two
  omega

/-- Remark on p. 264. Positive iteration leaves the postcritical set unchanged.
For the reverse inclusion, go back fewer than k steps from a critical point. -/
theorem postcritical_iterate (F : ThurstonMap S) {k : ℕ} (hk : 0 < k) :
    postcritical (F.f^[k]) (fun x => F.iterateDegree x k) = F.P := by
  ext y
  constructor
  · rintro ⟨z, h, n, rfl⟩
    change 1 < F.iterateDegree z k at h
    have hz : F.f^[k] z ∈ F.P := by
      by_contra hn
      rw [F.iterateDegree_eq_one hn] at h
      exact lt_irrefl _ h
    rw [Function.iterate_succ_apply]
    exact (F.mapsTo_P.iterate k).iterate n hz
  · rintro ⟨x, hx, n, rfl⟩
    let j := k - 1 - n % k
    have hm := Nat.mod_lt n hk
    have hj : j < k := by unfold j; omega
    obtain ⟨z, hz⟩ := (map_onto F).iterate j x
    have dvd : F.localDegree x ∣ F.iterateDegree z k := by
      have t := Finset.dvd_prod_of_mem (fun i => F.localDegree (F.f^[i] z))
        (Finset.mem_range.mpr hj)
      rw [hz] at t
      exact t
    have pos : 0 < F.iterateDegree z k :=
      Finset.prod_pos fun _ _ => (F.model _).1
    refine ⟨z, hx.trans_le (Nat.le_of_dvd pos dvd), n / k, ?_⟩
    have eq : k * (n / k + 1) = n + 1 + j := by
      rw [Nat.mul_succ]
      have := Nat.mod_add_div n k
      unfold j
      omega
    rw [← Function.iterate_mul, eq, Function.iterate_add_apply, hz]

/-- Local composition law for branched coverings in oriented coordinates.
The two charts at the intermediate point need not be equal. -/
theorem power_model_comp {f g : S → S} {x : S} {a b : ℕ}
    (hf : PowerModel f x a) (hg : PowerModel g (f x) b) :
    PowerModel (g ∘ f) x (a * b) := by
  obtain ⟨hb, u, v, ou, ov, ux, vx, uz, vz, near⟩ := hg
  obtain ⟨w, wx, ow, eq⟩ := adaptPower hf u ou ux uz
  have wz : w x = 0 := by
    by_contra ne
    exact pow_ne_zero a ne ((eq x wx).2.symm.trans uz)
  refine ⟨Nat.mul_pos hf.1 hb, w, v, ow, ov, wx, vx, wz, vz, ?_⟩
  filter_upwards [w.open_source.eventually_mem wx, hf.continuousAt.eventually near] with y hy h
  refine ⟨hy, h.2.1, ?_⟩
  rw [Function.comp_apply, h.2.2, (eq y hy).2, pow_mul]

namespace Composition

open Set

variable {F G H : ThurstonMap S} {n : ℕ}

/-- Count a composite fiber by its intermediate points, retaining the
local multiplicities of both maps. -/
theorem degree_formula (F G : ThurstonMap S) (y : S)
    (fin : ((G.f ∘ F.f) ⁻¹' {y}).Finite) :
    ∑ x ∈ fin.toFinset, F.localDegree x * G.localDegree (F.f x) = G.degree * F.degree := by
  classical
  have maps : ∀ x ∈ fin.toFinset, F.f x ∈ (G.fiber_finite y).toFinset :=
    fun x hx => (G.fiber_finite y).mem_toFinset.mpr (fin.mem_toFinset.mp hx)
  rw [← Finset.sum_fiberwise_of_maps_to maps, ← G.degree_formula y, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' : G.f z = y := (G.fiber_finite y).mem_toFinset.mp hz
  have e : fin.toFinset.filter (fun x => F.f x = z) = (F.fiber_finite z).toFinset := by
    ext x
    rw [Finset.mem_filter, fin.mem_toFinset, Set.Finite.mem_toFinset]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    change G.f (F.f x) = y
    rw [show F.f x = z from h, hz']
  rw [e, ← F.degree_formula z, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [show F.f x = z from (F.fiber_finite z).mem_toFinset.mp hx, Nat.mul_comm]

/-- Given the preceding iterate, build the actual next Thurston map. -/
theorem next_map (F G : ThurstonMap S) {k : ℕ}
    (map : G.f = F.f^[k]) (loc : G.localDegree = fun x => F.iterateDegree x k) :
    ∃ H : ThurstonMap S, H.f = G.f ∘ F.f ∧
      H.localDegree = (fun x => F.iterateDegree x (k + 1)) ∧
      H.degree = G.degree * F.degree ∧ H.P = F.P := by
  have loc' : (fun x => F.localDegree x * G.localDegree (F.f x)) =
      fun x => F.iterateDegree x (k + 1) := by
    funext x
    rw [loc]
    unfold ThurstonMap.iterateDegree
    rw [Finset.prod_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Nat.mul_comm]
  have marks : postcritical (G.f ∘ F.f) (fun x => F.localDegree x * G.localDegree (F.f x)) =
      F.P := by
    rw [map, ← Function.iterate_succ, loc']
    exact postcritical_iterate F (Nat.succ_pos _)
  have fin (y : S) : ((G.f ∘ F.f) ⁻¹' {y}).Finite :=
    (G.fiber_finite y).preimage' (fun z _ => F.fiber_finite z)
  let H : ThurstonMap S :=
    { sphere := F.sphere
      f := G.f ∘ F.f
      continuous := G.continuous.comp F.continuous
      localDegree := fun x => F.localDegree x * G.localDegree (F.f x)
      model := fun x => power_model_comp (F.model x) (G.model (F.f x))
      degree := G.degree * F.degree
      degree_ge_two := G.degree_ge_two.trans (Nat.le_mul_of_pos_right _ (by
        have := F.degree_ge_two
        omega))
      fiber_finite := fin
      degree_formula := fun y => degree_formula F G y (fin y)
      pcf := marks.symm ▸ (show F.P.Finite from F.pcf) }
  exact ⟨H, rfl, loc', rfl, marks⟩

/-- An inverse-image component already lies over a single component
of the intermediate inverse image. -/
theorem nested_component {A : Set S} {x : S} (hx : F.f x ∈ A) :
    connectedComponentIn (F.f ⁻¹' A) x =
      connectedComponentIn (F.f ⁻¹' connectedComponentIn A (F.f x)) x := by
  have h : x ∈ connectedComponentIn (F.f ⁻¹' A) x := mem_connectedComponentIn hx
  apply Set.Subset.antisymm _ (connectedComponentIn_mono x
    (Set.preimage_mono (connectedComponentIn_subset A (F.f x))))
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn h ?_
  apply Set.image_subset_iff.mp
  exact (isPreconnected_connectedComponentIn.image F.f F.continuous.continuousOn)
    |>.subset_connectedComponentIn (Set.mem_image_of_mem _ h)
      (Set.image_subset_iff.mpr (connectedComponentIn_subset _ _))

end Composition

end Surface
