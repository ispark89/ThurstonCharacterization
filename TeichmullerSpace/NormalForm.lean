/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Rigidity

@[expose] public section
/-! # Normalizing the sphere and a family with a critical two-cycle

The three marked points are sent to ∞, 0, 1. A totally invariant ∞
and a two-cycle 0 ↔ 1 with 0 the only preimage of 1 force the normalized
rational function to be 1 − z^d.
-/
open Set Polynomial
open scoped OnePoint Manifold
namespace Thurston.Sphere
noncomputable section

theorem normalize {p x y : Y} (px : p ≠ x) (py : p ≠ y) (xy : x ≠ y) :
    ∃ t : Y ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) t ∧
      t p = ∞ ∧ t x = ((0 : ℂ) : Y) ∧ t y = ((1 : ℂ) : Y) := by
  obtain ⟨s, ds, sp⟩ := send_to_infty p
  have nx : s x ≠ ∞ := fun h => px (s.injective (sp.trans h.symm))
  have ny : s y ≠ ∞ := fun h => py (s.injective (sp.trans h.symm))
  obtain ⟨a, ax⟩ := OnePoint.ne_infty_iff_exists.mp nx
  obtain ⟨b, by'⟩ := OnePoint.ne_infty_iff_exists.mp ny
  have ba : b - a ≠ 0 := sub_ne_zero.mpr fun h => xy (s.injective
    (ax.symm.trans ((congrArg OnePoint.some h.symm).trans by')))
  let f := ((Homeomorph.addRight (-a)).trans
    (Homeomorph.mulRight₀ (b - a)⁻¹ (inv_ne_zero ba))).onePointCongr
  have eq (z : ℂ) : f (z : Y) = (( (z + -a) * (b-a)⁻¹ : ℂ) : Y) := rfl
  have rat : RationalOnSphere f := by
    refine ⟨f.continuous, (X + C (-a)) * C (b-a)⁻¹, 1, one_ne_zero, isCoprime_one_right,
      fun z => ?_⟩
    simp [eq]
  refine ⟨s.trans f, rat.mdifferentiable.comp ds, ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, sp]; rfl
  · rw [Homeomorph.trans_apply, ← ax, eq, add_neg_cancel, zero_mul]
  · rw [Homeomorph.trans_apply, ← by', eq, ← sub_eq_add_neg, mul_inv_cancel₀ ba]

private theorem form_of_one_root (p : ℂ[X]) (root : ∀ z : ℂ, p.eval z = 1 ↔ z = 0)
    (at_one : p.eval 1 = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ z : ℂ, p.eval z = 1 - z^n := by
  let q : ℂ[X] := 1 - p
  have hq (z : ℂ) : q.eval z = 1 - p.eval z := by simp [q]
  have q1 : q.eval 1 = 1 := by rw [hq, at_one, sub_zero]
  have q0 : q.eval 0 = 0 := by rw [hq, (root _).mpr rfl, sub_self]
  have ne : q ≠ 0 := by intro e; simp [e] at q1
  have mult : q.roots = Multiset.replicate q.roots.card 0 := by
    apply Multiset.eq_replicate_of_mem
    intro z hz
    have h : q.eval z = 0 := (mem_roots ne).mp hz
    rw [hq, sub_eq_zero] at h
    exact (root _).mp h.symm
  have form (z : ℂ) : q.eval z = q.leadingCoeff * z ^ q.roots.card := by
    have e := (IsAlgClosed.splits q).eval_eq_prod_roots z
    rw [mult, Multiset.map_replicate, Multiset.prod_replicate, sub_zero] at e
    exact e
  have lc : q.leadingCoeff = 1 := by simpa [q1] using (form 1).symm
  refine ⟨q.roots.card, ?_, fun z => ?_⟩
  · by_contra! h
    have e := form 0
    simp [Nat.eq_zero_of_le_zero h, q0, lc] at e
  · have e := form z
    rw [hq, lc, one_mul] at e
    rw [← e, sub_sub_cancel]

def cycleMap (n : ℕ) := OnePoint.map (fun z : ℂ => 1 - z ^ n)

theorem cycleMap_card {n : ℕ} (hn : 0 < n) :
    (cycleMap n ⁻¹' {((0 : ℂ) : Y)}).ncard = n := by
  classical
  have he : {z : ℂ | z ^ n = 1} = ↑(nthRoots n (1 : ℂ)).toFinset := by
    ext z
    simp [mem_nthRoots hn]
  have sep := separable_X_pow_sub_C (1 : ℂ) (n := n) (by exact_mod_cast hn.ne') one_ne_zero
  have card : {z : ℂ | z ^ n = 1}.ncard = n := by
    rw [he, Set.ncard_coe_finset, nthRoots, Multiset.toFinset_card_of_nodup (nodup_roots sep),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]
  refine Eq.trans (Set.BijOn.ncard_eq (f := (OnePoint.some : ℂ → Y)) ?_).symm card
  refine ⟨?_, OnePoint.coe_injective.injOn, ?_⟩
  · intro z hz
    change ((1 - z ^ n : ℂ) : Y) = ((0 : ℂ) : Y)
    rw [show z ^ n = 1 from hz, sub_self]
  · intro y hy
    induction y using OnePoint.rec with
    | infty => exact False.elim (OnePoint.infty_ne_coe _ hy)
    | coe z =>
      have e : 1 - z ^ n = 0 := OnePoint.coe_injective hy
      exact ⟨z, (sub_eq_zero.mp e).symm, rfl⟩

theorem cycle_normal_form {T : Y → Y} (dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T)
    (inf : ∀ z, T z = ∞ ↔ z = ∞)
    (ram : ∀ z, T z = ((1 : ℂ) : Y) ↔ z = ((0 : ℂ) : Y))
    (one : T ((1 : ℂ) : Y) = ((0 : ℂ) : Y)) :
    T = cycleMap (T ⁻¹' {((0 : ℂ) : Y)}).ncard := by
  obtain ⟨p, hp⟩ := polynomial_of_total_infty dh inf
  have root (z : ℂ) : p.eval z = 1 ↔ z = 0 := by
    simpa only [hp, OnePoint.coe_eq_coe] using ram (z : Y)
  obtain ⟨n, hn, form⟩ := form_of_one_root p root
    (OnePoint.coe_injective ((hp 1).symm.trans one))
  have eq : T = cycleMap n := by
    funext y
    induction y using OnePoint.rec with
    | infty => exact (inf _).mpr rfl
    | coe z => rw [hp, form]; rfl
  rw [eq, cycleMap_card hn]

end
end Thurston.Sphere
