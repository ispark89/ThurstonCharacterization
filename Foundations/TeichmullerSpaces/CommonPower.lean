/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Pants.Pants

@[expose] public section

/-!
# The uniform matrix estimate in Douady–Hubbard Proposition 8.2 (p. 287)

The threshold works for *all* maps with the fixed degree and postcritical
cardinality. Only the individual matrix being tested needs radius below one.
-/
open Surface Thurston Filter Topology
namespace Surface

theorem common_power (d p : ℕ) :
    ∃ m : ℕ, 0 < m ∧
      ∀ (X : Type) [TopologicalSpace X] [ChartedSpace Plane X] (G : ThurstonMap X),
        G.degree = d → G.P.ncard = p → ∀ (n : ℕ) (Γ : StableMulticurve G n),
          Γ.radius < 1 → ∀ i, (∑ j, (Γ.matrix ^ m) i j) < (1 / 2 : ℝ) := by
  obtain ⟨fin, mem⟩ := lemma_1_2 d p
  have ev : ∀ᶠ k : ℕ in atTop, ∀ A ∈ possibleMatrices d p,
      spectralRadius ℂ (A.2.map (algebraMap ℝ ℂ)) < 1 →
      ∀ i, (∑ j, (A.2 ^ k) i j) < (1 / 2 : ℝ) := by
    apply (eventually_all_finite fin).mpr
    intro A _
    let s := spectralRadius ℂ (A.2.map (algebraMap ℝ ℂ))
    by_cases hs : s < 1
    · have hfin := (hs.trans ENNReal.one_lt_top).ne
      have lt : s.toReal < 1 := by
        simpa only [ENNReal.toReal_one] using
          (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hs
      obtain ⟨r, sr, hr⟩ := exists_between lt
      have pos := ENNReal.toReal_nonneg.trans_lt sr
      have bound : s < ENNReal.ofReal r := (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr sr
      have decay := NonnegativeMatrix.eventually_row_sum_lt_pow (A := A.2) pos bound
      have small := (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le hr).eventually
        (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
      filter_upwards [decay, small] with k hk hk'
      exact fun _ i => (hk i).trans hk'
    · exact Eventually.of_forall fun _ h => (hs h).elim
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop (0 : ℕ)).and ev).exists
  exact ⟨m, hm, fun X _ _ G hd hp n Γ => hm' _ (mem X G hd hp n Γ)⟩

end Surface
