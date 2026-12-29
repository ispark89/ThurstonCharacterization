/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.BeltramiEquation

@[expose] public section
/-! # Pasting countably many Beltrami coefficients

A common bound strictly below one lets us encode countably many local
equations by a single coefficient. Taking a supremum over the individual
strict inequalities alone would not suffice.
-/
open Set Filter MeasureTheory
noncomputable section
namespace Surface.Beltrami

/-- Paste on disjoint open sets and extend by zero on the complement.
All representative bounds are combined on a single conull set. -/
theorem paste_disks (D : ℕ → Set ℂ) (op : ∀ i, IsOpen (D i))
    (dis : Pairwise (fun i j => Disjoint (D i) (D j))) (u : ℕ → Coeff)
    {k : ℝ} (lt : k < 1) (bd : ∀ i, ‖u i‖ ≤ k) :
    ∃ μ : Disk, ∀ i, ∀ᵐ z : ℂ, z ∈ D i → μ.val z = u i z := by
  have nonneg : 0 ≤ k := (norm_nonneg _).trans (bd 0)
  have ms (i : ℕ) := (op i).measurableSet
  obtain ⟨g,mg,eq⟩ := exists_measurable_piecewise D ms (fun i => ⇑(u i))
    (fun i => (Lp.stronglyMeasurable (u i)).measurable) (by
      intro i j ne z hz
      exact (Set.disjoint_left.mp (dis ne) hz.1 hz.2).elim)
  let f := (⋃ i, D i).indicator g
  have mf : Measurable f := mg.indicator (.iUnion ms)
  have on_piece (i : ℕ) (z : ℂ) (hz : z ∈ D i) : f z = u i z :=
    (indicator_of_mem (mem_iUnion.mpr ⟨i,hz⟩) g).trans (eq i hz)
  have hb : ∀ᵐ z : ℂ, ‖f z‖ ≤ k := by
    filter_upwards [ae_all_iff.mpr (fun i => ae_bound (u i))] with z h
    by_cases hx : z ∈ ⋃ i, D i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [on_piece i z hi]
      exact (h i).trans (bd i)
    · rw [show f z = 0 from indicator_of_notMem hx _,norm_zero]
      exact nonneg
  have lp : MemLp f ⊤ volume := memLp_top_of_bound mf.aestronglyMeasurable k hb
  have hn : ‖lp.toLp f‖ ≤ k := by
    apply Lp.norm_le_of_ae_bound_top nonneg
    filter_upwards [lp.coeFn_toLp,hb] with z hz h using hz.symm ▸ h
  refine ⟨⟨lp.toLp f,mem_ball_zero_iff.mpr (hn.trans_lt lt)⟩,?_⟩
  intro i
  filter_upwards [lp.coeFn_toLp] with z hz hi
  exact hz.trans (on_piece i z hi)

/-- The unit disks centered at the even nonnegative integers are disjoint. -/
theorem disjoint_centers :
    ∃ w : ℕ → ℂ, Pairwise (fun i j => Disjoint (Metric.ball (w i) 1) (Metric.ball (w j) 1)) := by
  refine ⟨fun i => ((2 * (i : ℝ) : ℝ) : ℂ),?_⟩
  intro i j ne
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm,← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
  rcases lt_or_gt_of_ne ne with e|e
  · have b : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt e
    exact le_trans (by linarith : (1 : ℝ) + 1 ≤ -(2 * (i : ℝ) - 2 * (j : ℝ))) (neg_le_abs _)
  · have b : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt e
    exact le_trans (by linarith : (1 : ℝ) + 1 ≤ 2 * (i : ℝ) - 2 * (j : ℝ)) (le_abs_self _)

end Surface.Beltrami
end
