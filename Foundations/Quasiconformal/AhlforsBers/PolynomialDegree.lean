/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import TeichmullerSpace.Automorphism
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
/-! # A polynomial injective away from a compact set has degree one. -/
open Set Polynomial
noncomputable section
namespace Quasiconformal.AhlforsBers

theorem polynomial_natDegree_one_of_injOn_compl (p : ℂ[X]) {K : Set ℂ}
    (hK : IsCompact K) (hi : InjOn p.eval Kᶜ) (hp : 0 < p.natDegree) :
    p.natDegree = 1 := by
  classical
  have hd : p.derivative ≠ 0 := by simpa only [ne_eq,derivative_eq_zero] using hp.ne'
  let E : Set ℂ := p.eval '' K ∪ p.eval '' (p.derivative.roots.toFinset : Set ℂ)
  have hc : IsCompact E := (hK.image p.continuous).union
    ((p.derivative.roots.toFinset.finite_toSet.image _).isCompact)
  obtain ⟨w,hw⟩ : ∃ w, w ∉ E := by
    by_contra! H
    exact hc.ne_univ (eq_univ_of_forall H)
  let Q := p - C w
  have hdeg : Q.natDegree = p.natDegree := natDegree_sub_C
  have hQ : Q ≠ 0 := by intro h; rw [h,natDegree_zero] at hdeg; omega
  have hder : Q.derivative = p.derivative := by simp [Q]
  have roots (z : ℂ) (hz : z ∈ Q.roots) : z ∉ K ∧ p.eval z = w ∧ ¬p.derivative.IsRoot z := by
    have he : p.eval z = w := by
      have e := (mem_roots hQ).mp hz
      simpa [Q,Polynomial.IsRoot,sub_eq_zero] using e
    refine ⟨fun hk => hw (Or.inl ⟨z,hk,he⟩),he,?_⟩
    intro hr
    apply hw
    exact Or.inr ⟨z,Multiset.mem_toFinset.mpr ((mem_roots hd).mpr hr),he⟩
  have hn : Q.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    by_cases hz : z ∈ Q.roots
    · rw [count_roots]
      have h := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Q z (hder.symm ▸ hd)
      rw [hder,rootMultiplicity_eq_zero (roots z hz).2.2] at h
      omega
    · rw [Multiset.count_eq_zero.mpr hz]
      decide
  have hcard : Q.roots.toFinset.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    have h1 := roots a (Multiset.mem_toFinset.mp ha)
    have h2 := roots b (Multiset.mem_toFinset.mp hb)
    exact hi h1.1 h2.1 (h1.2.1.trans h2.2.1.symm)
  rw [Multiset.toFinset_card_of_nodup hn,IsAlgClosed.card_roots_eq_natDegree,hdeg] at hcard
  omega

end Quasiconformal.AhlforsBers
end
