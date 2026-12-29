/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.WeakCoefficient

@[expose] public section
/-! # Gluing a uniformly bounded family of local Beltrami coefficients -/
open Set Filter MeasureTheory
namespace Surface.Weyl

/-- Choose a countable subcover and disjointify it to select measurable
representatives. For each original patch only countably many null sets
then have to be discarded, even when the original family is uncountable. -/
theorem glue_coefficient {ι : Type} {U : ι → Set ℂ} (op : ∀ i, IsOpen (U i))
    {u : ι → Beltrami.Coeff} {k : ℝ} (hk : 0 ≤ k) (lt : k < 1)
    (bd : ∀ i, ‖u i‖ ≤ k)
    (eq : ∀ i j, ∀ᵐ z : ℂ, z ∈ U i → z ∈ U j → u i z = u j z) :
    ∃ ν : Beltrami.Disk, ‖ν.val‖ ≤ k ∧ ∀ i, ∀ᵐ z : ℂ, z ∈ U i → ν.val z = u i z := by
  rcases isEmpty_or_nonempty ι with empty | nonempty
  · refine ⟨⟨0,mem_ball_zero_iff.mpr (by simp)⟩,by simpa using hk,fun i => isEmptyElim i⟩
  obtain ⟨a,cov⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i, U i)).indexed_countable_subcover
    U op Subset.rfl
  let V := disjointed (fun n => U (a n))
  have ms : ∀ n, MeasurableSet (V n) :=
    MeasurableSet.disjointed (fun n => (op (a n)).measurableSet)
  have sub (n : ℕ) : V n ⊆ U (a n) := disjointed_subset (fun n => U (a n)) n
  have cover : (⋃ i, U i) ⊆ ⋃ n, V n := by
    rw [show (⋃ n, V n) = ⋃ n, U (a n) from iUnion_disjointed]
    exact cov
  obtain ⟨g,mg,onV⟩ := exists_measurable_piecewise V ms (fun n => ⇑(u (a n)))
    (fun n => (Lp.stronglyMeasurable (u (a n))).measurable) (by
      intro n m ne z hz
      exact (Set.disjoint_left.mp (disjoint_disjointed (fun n => U (a n)) ne) hz.1 hz.2).elim)
  let f := (⋃ n, V n).indicator g
  have mf : Measurable f := mg.indicator (.iUnion ms)
  have on_piece (n : ℕ) (z : ℂ) (hz : z ∈ V n) : f z = u (a n) z :=
    (indicator_of_mem (mem_iUnion.mpr ⟨n,hz⟩) g).trans (onV n hz)
  have hb : ∀ᵐ z : ℂ, ‖f z‖ ≤ k := by
    filter_upwards [ae_all_iff.mpr (fun n => Beltrami.ae_bound (u (a n)))] with z h
    by_cases hx : z ∈ ⋃ n, V n
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      rw [on_piece n z hn]
      exact (h n).trans (bd (a n))
    · simpa [f,hx] using hk
  have lp : MemLp f ⊤ volume := memLp_top_of_bound mf.aestronglyMeasurable k hb
  have hn : ‖lp.toLp f‖ ≤ k := by
    apply Lp.norm_le_of_ae_bound_top hk
    filter_upwards [lp.coeFn_toLp,hb] with z hz h using hz.symm ▸ h
  refine ⟨⟨lp.toLp f,mem_ball_zero_iff.mpr (hn.trans_lt lt)⟩,hn,?_⟩
  intro i
  filter_upwards [lp.coeFn_toLp,ae_all_iff.mpr (fun n => eq (a n) i)] with z hz h hi
  obtain ⟨n,hv⟩ := mem_iUnion.mp (cover (mem_iUnion.mpr ⟨i,hi⟩))
  exact hz.trans ((on_piece n z hv).trans (h n (sub n hv) hi))

end Surface.Weyl
