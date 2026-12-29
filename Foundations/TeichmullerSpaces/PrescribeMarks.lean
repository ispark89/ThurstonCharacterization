/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.FiniteMove
public import TeichmullerSpace.Quadratic

@[expose] public section
/-! # Prescribing a postcritical set on a marked sphere

Place the prescribed points at infinity and consecutive nonnegative
integers in source coordinates. In target coordinates their successors
are the squares of those positions. The two critical points lie on this
single cycle, so the postcritical set consists of exactly the given points.
-/
open Surface Thurston Thurston.Sphere Set Function
open scoped OnePoint Thurston.Sphere
noncomputable section
namespace Surface
namespace Prescribed
open Thurston.Quadratic

private def positions {n : ℕ} (i : Fin (n + 1)) : Y :=
  Fin.cases ∞ (fun j => ((j.val : ℂ) : Y)) i

private theorem squares {n : ℕ} :
    Injective (poly 0 ∘ @positions n) := by
  intro i j eq
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [positions] at eq ⊢
  rename_i x y
  have h : x.val ^ 2 = y.val ^ 2 := by exact_mod_cast eq
  exact Fin.ext ((Nat.pow_left_injective (by decide : 2 ≠ 0)) h)

private theorem images {n : ℕ} {S : Type} {P : Set S} (p : Fin (n+1) ≃ P) (f : S → S)
    (d : S → ℕ) (critical : 1 < d (p 0))
    (cycle : ∀ i, f (p i) = p (finRotate _ i)) :
    P ⊆ postcritical f d := by
  have all (k : ℕ) (hk : k < n+1) : f (p ⟨k,hk⟩) ∈ postcritical f d := by
    induction k with
    | zero => exact criticalValue_mem critical
    | succ k ih =>
      have e := ih (by omega)
      rw [cycle,finRotate_of_lt (by omega : k < n)] at e
      exact postcritical_forward f d e
  intro y hy
  obtain ⟨i,hi⟩ := (finRotate (n+1)).surjective (p.symm ⟨y,hy⟩)
  have mem := all i.val i.isLt
  rw [Fin.eta,cycle,hi,p.apply_symm_apply] at mem
  exact mem

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S] {P : Set S}

private theorem realization (sphere : Nonempty (S ≃ₜ Y)) (fin : P.Finite)
    (match_points : ∀ t : P → Y, Injective t →
      ∃ m : S ≃ₜ Y, PositiveMarking m ∧ ∀ p : P, m p = t p)
    {n : ℕ} (hn : 0 < n) (p : Fin (n+1) ≃ P) :
    ∃ F : ThurstonMap S, F.P = P := by
  let u := @positions n ∘ p.symm
  let v := poly 0 ∘ @positions n ∘ (finRotate (n+1)).symm ∘ p.symm
  have inj : Injective (@positions n) := fun _ _ h => squares (congrArg (poly 0) h)
  obtain ⟨b,hb,sb⟩ := match_points u (inj.comp p.symm.injective)
  obtain ⟨a,ha,sa⟩ := match_points v (squares.comp ((finRotate (n+1)).symm.injective.comp p.symm.injective))
  let f := a.symm ∘ poly 0 ∘ b
  let d := Quadratic.multiplicity ∘ b
  have eq (x : S) : poly 0 (b x) = a (f x) := (a.apply_symm_apply _).symm
  have src (i : Fin (n+1)) : b (p i) = positions i := by rw [sb];simp [u]
  have cycle (i : Fin (n+1)) : f (p i) = p (finRotate _ i) := by
    apply a.injective
    rw [← eq,src,sa]
    simp [v]
  have crit : 1 < d (p 0) := by simp [d,src,positions,Quadratic.multiplicity]
  have crit_in (x : S) (hx : 1 < d x) : x ∈ P := by
    by_cases at_inf : b x = ∞
    · have h : x = p 0 := b.injective (by rw [at_inf,src];rfl)
      exact h.symm ▸ (p 0).property
    by_cases at_zero : b x = ((0 : ℂ) : Y)
    · let i := (⟨0,hn⟩ : Fin n).succ
      have h : x = p i := b.injective (by rw [at_zero,src];simp [i,positions])
      exact h.symm ▸ (p i).property
    simp [d,Quadratic.multiplicity,at_inf,at_zero] at hx
  have forward : MapsTo f P P := by
    intro x hx
    obtain ⟨i,hi⟩ := p.surjective ⟨x,hx⟩
    have e : (p i).val = x := congrArg Subtype.val hi
    rw [← e,cycle]
    exact (p _).property
  have pc : postcritical f d = P := by
    apply Subset.antisymm _ (images p f d crit cycle)
    rintro _ ⟨x,hx,k,rfl⟩
    exact forward.iterate (k+1) (crit_in x hx)
  have model (x : S) : PowerModel f x (d x) :=
    PowerModel.change_coordinates (Positive.of_marking ha) (Positive.of_marking hb)
      eq (Quadratic.model 0 _)
  have finite (y : S) : (f ⁻¹' {y}).Finite := by
    apply ((Quadratic.finite 0 (a y)).image b.symm).subset
    intro x hx
    exact ⟨b x,(eq x).trans (congrArg a (show f x = y from hx)),b.symm_apply_apply _⟩
  have degree (y : S) : ∑ x ∈ (finite y).toFinset, d x = 2 := by
    rw [← Quadratic.degree 0 (a y)]
    apply Finset.sum_bij (fun z _ => b z)
    · intro z hz
      rw [Set.Finite.mem_toFinset] at hz ⊢
      exact (eq z).trans (congrArg a (show f z = y from hz))
    · exact fun _ _ _ _ e => b.injective e
    · intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      refine ⟨b.symm x,(finite y).mem_toFinset.mpr ?_,b.apply_symm_apply _⟩
      change f (b.symm x) = y
      apply a.injective
      rw [← eq,b.apply_symm_apply]
      exact hx
    · exact fun _ _ => rfl
  exact ⟨⟨sphere,f,PowerModel.continuous model,d,model,2,by decide,finite,degree,pc.symm ▸ fin⟩,pc⟩

end Prescribed

/-- Every set of at least three specified points can be the postcritical
set of a degree-two branched self-cover. -/
theorem prescribe_marks {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
    (sphere : Nonempty (S ≃ₜ Y)) (fin : P.Finite) (hp : 3 ≤ P.ncard) :
    ∃ F : ThurstonMap S, F.P = P := by
  let := fin.fintype
  have size : Fintype.card P = P.ncard - 1 + 1 := by
    rw [fintypeCard_eq_ncard]
    omega
  exact Prescribed.realization sphere fin (marked_positions sphere fin) (n := P.ncard-1)
    (by omega) (Fintype.equivFinOfCardEq size).symm

end Surface
end
