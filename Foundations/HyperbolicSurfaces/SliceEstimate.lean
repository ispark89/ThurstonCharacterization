/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.Straighten

@[expose] public section
/-! # Reciprocal lengths from a collar subdivision

A geodesic can occur more than once among the straightened slice cores.
For each listed short trace, all its slices together have modulus at most
the height of the cyclic cylinder. Each unlisted slice contributes at
most π/(2L), and there are at most r + 1 slices after filling r points.
-/
open Set
open scoped Manifold ContDiff
noncomputable section
namespace Surface
open Collar

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y] {P : Finset X} {C : Cover X} {D : Cover Y}
  [T2Space X] [T2Space Y] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]

namespace Collar.Cuts

/-- Apply Grötzsch in a single cyclic cylinder to an arbitrary group
of disjoint subannuli representing its central geodesic. -/
theorem group_bound {n : ℕ} (t : Finset (Fin n)) (k : ClosedGeodesic D)
    (V : Fin n → Set Y) (m : Fin n → ℝ)
    (disj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (ann : ∀ i ∈ t, AnnulusInClass k (V i) (m i)) :
    (∑ i ∈ t, m i) ≤ Real.pi / (2 * k.length) := by
  let e : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  have bound := External.cyclic_packing inferInstance inferInstance inferInstance inferInstance
    (Filling.identity Y) k (fun _ : Fin t.card => k) (fun i => V (e i).val)
    (fun i => m (e i).val) (fun _ => Filling.same_self k)
    (fun i => ann _ (e i).property)
    (fun i j ne => disj _ _ (fun eq => ne (e.injective (Subtype.ext eq))))
  rw [← Finset.sum_coe_sort,← e.sum_comp]
  exact bound

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- Group slices by short trace, with a separate error term for the
unmatched ones. No length equality for reparametrizations is needed. -/
theorem grouped {j : Filling Y P} {g : ClosedGeodesic C}
    {n s : ℕ} {L : ℝ} (hL : 0 < L) (small : L < shortLimit)
    {a : Fin s → ClosedGeodesic D} (list : ShortList j g L a)
    (V : Fin n → Set Y) (m : Fin n → ℝ) (hn : n ≤ P.card + 1)
    (disj : ∀ i k, i ≠ k → Disjoint (V i) (V k))
    (data : ∀ i, ∃ h : ClosedGeodesic D, AnnulusInClass h (V i) (m i) ∧ j.SameClass g h ∧
      (h.Simple → ∀ k : ClosedGeodesic D, k.Simple → k.trace = h.trace → AnnulusInClass k (V i) (m i))) :
    (∑ i, m i) ≤ Real.pi / 2 * (((P.card : ℝ) + 1) / L + ∑ i, 1 / (a i).length) := by
  classical
  choose b hb same ann using data
  have assign (i : Fin n) : ∃ k : Option (Fin s),
      (k = none → L ≤ (b i).length) ∧
      ∀ w, k = some w → (b i).length < L ∧ (a w).trace = (b i).trace := by
    by_cases sh : (b i).length < L
    · obtain ⟨w,eq⟩ := list.exhaustive _ sh (same i)
      refine ⟨some w,by simp,?_⟩
      rintro v h
      rw [← Option.some.inj h]
      exact ⟨sh,eq.symm⟩
    exact ⟨none, fun _ => not_lt.mp sh, by simp⟩
  choose tag long linked using assign
  let fiber (k : Option (Fin s)) := Finset.univ.filter (fun i => tag i = k)
  have short (w : Fin s) : (∑ i ∈ fiber (some w), m i) ≤ Real.pi / 2 * (1 / (a w).length) := by
    have simple : (a w).Simple := by
      apply ClosedGeodesic.simple_of_noCrossing
      intro cross
      linarith [HyperbolicSurface.self_crossing_bound Y D (a w) cross, list.short w, shortLimit_pos]
    rw [← modulus_scale]
    apply group_bound _ _ V m disj
    intro i hi
    obtain ⟨sh,eq⟩ := linked i w (Finset.mem_filter.mp hi).2
    have hs : (b i).Simple := by
      apply ClosedGeodesic.simple_of_noCrossing
      intro cross
      linarith [HyperbolicSurface.self_crossing_bound Y D (b i) cross,shortLimit_pos]
    exact ann i hs _ simple eq
  have error : (∑ i ∈ fiber none, m i) ≤ Real.pi / 2 * (((P.card : ℝ) + 1) / L) := by
    calc
      _ ≤ ∑ _i ∈ fiber none, (Real.pi / 2 * (1 / L)) := by
        apply Finset.sum_le_sum
        intro i hi
        refine (hb i).le_cyclic.trans ?_
        rw [modulus_scale]
        exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le hL (long i (Finset.mem_filter.mp hi).2)) (by positivity)
      _ = Real.pi / 2 * ((fiber none).card / (L : ℝ)) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        ring
      _ ≤ _ := by
        have num : (fiber none).card ≤ P.card + 1 :=
          (Finset.card_filter_le _ _).trans (by simpa using hn)
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast num) hL.le) (by positivity)
  rw [← Finset.sum_fiberwise Finset.univ tag,Fintype.sum_option,mul_add,Finset.mul_sum]
  exact add_le_add error (Finset.sum_le_sum fun w _ => short w)

end Collar.Cuts
end Surface
end
