/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Obstruction
public import TeichmullerSpace.Covering

@[expose] public section
/-! # Finiteness of Thurston matrices and a uniform bound below one

We bound the number of possible entries by counting sheets, without
assuming a finite set of isotopy classes of curves. The bound on multicurve
size is a separate topological input.
-/
open Surface Set
namespace Thurston
variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  {F : ThurstonMap S} {n : ℕ}

namespace StableMulticurve
variable (Γ : StableMulticurve F n)

/-- Distinct components in the full inverse image cannot share a sheet. -/
theorem lifts_disjoint (j : Fin n) :
    (↑(Γ.lifts j) : Set (Set S)).PairwiseDisjoint id := by
  intro D hD E hE ne
  obtain ⟨x, _, hx⟩ := ((Γ.mem_lifts j D).mp hD).1
  obtain ⟨y, _, hy⟩ := ((Γ.mem_lifts j E).mp hE).1
  subst D E
  exact Set.disjoint_left.mpr fun _ h k =>
    ne ((connectedComponentIn_eq h).trans (connectedComponentIn_eq k).symm)

/-- The sum can be strictly smaller than the total degree, because
inessential or peripheral inverse images were discarded. -/
theorem sum_degree_le (j : Fin n) :
    ∑ D ∈ Γ.lifts j, Γ.degree j D ≤ F.degree := by
  classical
  obtain ⟨e⟩ := (Γ.essential j).1
  let y : S := (e.symm 1).val
  have hy : y ∈ Γ.curve j := (e.symm 1).property
  have notP : y ∉ F.P := Set.disjoint_left.mp (Γ.essential j).2.1 hy
  let t := (F.fiber_finite y).toFinset
  let s (D : Set S) := t.filter (· ∈ D)
  have card (D : Set S) (hD : D ∈ Γ.lifts j) : Γ.degree j D = (s D).card := by
    have eq : D ∩ F.f ⁻¹' {y} = ↑(s D) := by
      ext x
      simp only [s, t, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_inter_iff, and_comm]
    rw [← Γ.fiber_card j D hD y hy, eq, Set.ncard_coe_finset]
  have dis : (↑(Γ.lifts j) : Set (Set S)).PairwiseDisjoint s := by
    intro D hD E hE ne
    apply Finset.disjoint_left.mpr
    intro x hd he
    exact Set.disjoint_left.mp (Γ.lifts_disjoint j hD hE ne) (Finset.mem_filter.mp hd).2
      (Finset.mem_filter.mp he).2
  rw [Finset.sum_congr rfl card, ← Finset.card_biUnion dis, ← F.card_fiber_off_P notP,
    Set.ncard_eq_toFinset_card _ (F.fiber_finite y)]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨D, _, hd⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_filter.mp hd).1

theorem card_lifts_le (j : Fin n) : (Γ.lifts j).card ≤ F.degree := by
  calc
    _ = ∑ _D ∈ Γ.lifts j, 1 := by simp
    _ ≤ ∑ D ∈ Γ.lifts j, Γ.degree j D := Finset.sum_le_sum (Γ.degree_pos j)
    _ ≤ _ := Γ.sum_degree_le j

theorem degree_le (j : Fin n) {D : Set S} (hd : D ∈ Γ.lifts j) :
    Γ.degree j D ≤ F.degree :=
  (Finset.single_le_sum (f := Γ.degree j) (fun _ _ => Nat.zero_le _) hd).trans
    (Γ.sum_degree_le j)

end StableMulticurve

/-- Sums of at most d terms chosen from a finite set, allowing repetitions. -/
def sums (A : Set ℝ) : ℕ → Set ℝ
  | 0 => {0}
  | d + 1 => insert 0 (Set.image2 (· + ·) A (sums A d))

theorem sums_finite {A : Set ℝ} (h : A.Finite) (d : ℕ) : (sums A d).Finite := by
  induction d with
  | zero => exact finite_singleton _
  | succ _ ih => exact (h.image2 (· + ·) ih).insert _

theorem mem_sums {ι : Type} {A : Set ℝ} (f : ι → ℝ) (t : Finset ι) {d : ℕ}
    (hc : t.card ≤ d) (hf : ∀ x ∈ t, f x ∈ A) : (∑ x ∈ t, f x) ∈ sums A d := by
  classical
  induction d generalizing t with
  | zero =>
    have ht := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    simp [ht, sums]
  | succ d ih =>
    rcases t.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h, sums]
    rw [← Finset.add_sum_erase _ _ hx, sums]
    refine Or.inr ⟨f x, hf x hx, _, ih (t.erase x) ?_ ?_, rfl⟩
    · rw [Finset.card_erase_of_mem hx]
      omega
    · exact fun y hy => hf y (Finset.mem_of_mem_erase hy)

/-- A finite set depending only on the topological degree. -/
noncomputable def entrySet (d : ℕ) : Set ℝ :=
  sums ((fun k : ℕ => (1 : ℝ) / (k : ℝ)) '' Set.Icc 1 d) d

theorem finite_entrySet (d : ℕ) : (entrySet d).Finite :=
  sums_finite ((Set.finite_Icc _ _).image _) _

theorem StableMulticurve.matrix_mem (Γ : StableMulticurve F n) (i j : Fin n) :
    Γ.matrix i j ∈ entrySet F.degree := by
  classical
  apply mem_sums
  · exact (Finset.card_filter_le _ _).trans (Γ.card_lifts_le j)
  · intro D h
    have hd := (Finset.mem_filter.mp h).1
    exact ⟨Γ.degree j D, ⟨Γ.degree_pos j D hd, Γ.degree_le j hd⟩, rfl⟩

namespace ThurstonMap
variable (F : ThurstonMap S)

theorem finite_matrices (n : ℕ) :
    (Set.range (fun Γ : StableMulticurve F n => Γ.matrix)).Finite := by
  have hf : {f : Fin n → Fin n → ℝ | ∀ i j, f i j ∈ entrySet F.degree}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => finite_entrySet _
  apply (hf.image Matrix.of).subset
  rintro _ ⟨Γ, rfl⟩
  exact ⟨fun i j => Γ.matrix i j, Γ.matrix_mem, rfl⟩

theorem finite_radii (n : ℕ) :
    (Set.range (fun Γ : StableMulticurve F n => Γ.radius)).Finite := by
  apply ((F.finite_matrices n).image (fun A => spectralRadius ℂ (A.map (algebraMap ℝ ℂ)))).subset
  rintro _ ⟨Γ, rfl⟩
  exact ⟨Γ.matrix, ⟨Γ, rfl⟩, rfl⟩

/-- Uniformity over every multicurve up to a prescribed size, even if
there are infinitely many isotopy classes of that size. -/
theorem uniform_radius_bound (N : ℕ) (h : ¬ HasObstruction F) :
    ∃ r : ENNReal, r < 1 ∧ ∀ n ≤ N, ∀ Γ : StableMulticurve F n, Γ.radius ≤ r := by
  classical
  have hf := (Set.finite_Iic N).biUnion fun n _ => F.finite_radii n
  refine ⟨hf.toFinset.sup id, (Finset.sup_lt_iff (show (⊥ : ENNReal) < 1 from zero_lt_one)).mpr ?_, ?_⟩
  · intro r hr
    obtain ⟨n, ht⟩ := Set.mem_iUnion.mp (hf.mem_toFinset.mp hr)
    obtain ⟨_, ⟨Γ, rfl⟩⟩ := Set.mem_iUnion.mp ht
    exact (noObstruction_iff F).mp h n Γ
  intro n hn Γ
  exact Finset.le_sup (f := id) (hf.mem_toFinset.mpr
    (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, ⟨Γ, rfl⟩⟩⟩))

end ThurstonMap
end Thurston
