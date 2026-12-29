/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.GlobalPieces
public import Mathlib.Topology.EMetricSpace.PathLength

@[expose] public section
open Set
open scoped ENNReal
namespace Teichmuller.Hubbard

/-- An increment bound along an arbitrary parametrized path bounds its length,
by summation over every ordered subdivision. -/
theorem path_upper {Y : Type} [MetricSpace Y] {a b : Y} (p : Path a b)
    {T : ℝ} (_tp : 0 < T) {F : ℝ → ℝ}
    (bound : ∀ u v : unitInterval, u ≤ v → dist (p u) (p v) ≤ F (T*v.val) - F (T*u.val)) :
    p.length ≤ ENNReal.ofReal (F T - F 0) := by
  let g := fun t : unitInterval => F (T*t.val)
  have mono : Monotone g := fun u v h => sub_nonneg.mp (dist_nonneg.trans (bound u v h))
  rw [p.length_eq_eVariationOn]
  apply iSup_le _
  rintro ⟨n,⟨u,hu,_⟩⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (g (u (i+1)) - g (u i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [edist_dist,dist_comm]
      exact ENNReal.ofReal_le_ofReal (bound _ _ (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (g (u (i+1)) - g (u i))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      exact fun i _ => sub_nonneg.mpr (mono (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (g (u n) - g (u 0)) := by rw [Finset.sum_range_sub (fun i => g (u i))]
    _ ≤ ENNReal.ofReal (g 1 - g 0) := ENNReal.ofReal_le_ofReal
      (sub_le_sub (mono (show u n ≤ 1 from (u n).property.2))
        (mono (show 0 ≤ u 0 from (u 0).property.1)))
    _ = _ := by simp [g]
end Teichmuller.Hubbard
