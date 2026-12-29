/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Levy
public import TeichmullerSpace.MatrixBounds

@[expose] public section

/-! # Uniform exponential decay of powers of unobstructed Thurston matrices

The time after which all row sums contract depends on the map and the
upper bound on the size of a multicurve. It is independent of the isotopy
classes and hence applies to infinite collections of stable multicurves.
-/

open Matrix Filter Topology Surface
open scoped Matrix.Norms.Operator NNReal ENNReal
namespace Thurston

namespace NonnegativeMatrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- Every rate strictly above the spectral radius bounds the row sums of
all sufficiently large powers. -/
theorem eventually_row_sum_lt_pow {r : ℝ} (hr : 0 < r)
    (hs : spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) < ENNReal.ofReal r) :
    ∀ᶠ k : ℕ in atTop, ∀ i, (∑ j, (A ^ k) i j) < r ^ k := by
  let C := A.map (algebraMap ℝ ℂ)
  have hg := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius C).eventually
    (gt_mem_nhds hs)
  filter_upwards [hg, eventually_gt_atTop 0] with k hk hp
  intro i
  have hnorm : ‖C ^ k‖ < r ^ k := by
    have h : ‖C ^ k‖ ^ (1 / (k : ℝ)) < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hk
    rw [one_div] at h
    have h' := pow_lt_pow_left₀ h (Real.rpow_nonneg (norm_nonneg _) _) hp.ne'
    rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) hp.ne'] at h'
  apply lt_of_le_of_lt _ hnorm
  unfold C
  rw [← Matrix.map_pow, Matrix.linfty_opNorm_def]
  apply le_trans _ (NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun a => ∑ j, ‖(A ^ k).map (algebraMap ℝ ℂ) a j‖₊) (Finset.mem_univ i)))
  rw [NNReal.coe_sum]
  apply Finset.sum_le_sum
  intro j _
  change (A ^ k) i j ≤ (‖((A ^ k) i j : ℂ)‖₊ : ℝ)
  rw [coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  exact le_abs_self _

/-- A finite test for any proposed power. No convergence proof is needed
to use a successful row-sum test. -/
theorem radius_lt_one_iff_power [Nonempty ι] (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) < 1 ↔
      ∃ k : ℕ, 0 < k ∧ ∀ i, (∑ j, (A ^ k) i j) < 1 := by
  constructor
  · intro hr
    obtain ⟨k, hk, h⟩ := exists_power_row_sum_lt_one hr
    exact ⟨k, hk, fun i => by simpa [Matrix.mulVec, dotProduct] using h i⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨v, hv, hd⟩ := weights_of_power hA hk
      (fun i => by simpa [Matrix.mulVec, dotProduct] using h i)
    exact (radius_lt_one_iff hA).mpr ⟨v, fun i => zero_lt_one.trans_le (hv i), hd⟩

end NonnegativeMatrix

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S] {F : ThurstonMap S} {n : ℕ}

theorem StableMulticurve.radius_lt_one_iff_power (Γ : StableMulticurve F n) :
    Γ.radius < 1 ↔ ∃ k : ℕ, 0 < k ∧ ∀ i, (∑ j, (Γ.matrix ^ k) i j) < 1 := by
  let := Fin.pos_iff_nonempty.mp Γ.nonempty
  exact NonnegativeMatrix.radius_lt_one_iff_power Γ.matrix_nonneg

namespace ThurstonMap
variable (F : ThurstonMap S)

/-- A common exponential rate and a common threshold work simultaneously
for all stable multicurves with at most N components. -/
theorem uniform_power_decay (N : ℕ) (h : ¬ HasObstruction F) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ n ≤ N,
      ∀ (Γ : StableMulticurve F n) (i : Fin n), (∑ j, (Γ.matrix ^ k) i j) < r ^ k := by
  obtain ⟨s, hs, bound⟩ := F.uniform_radius_bound N h
  have finite := (hs.trans ENNReal.one_lt_top).ne
  have real_lt : s.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal finite ENNReal.one_ne_top).mpr hs
  obtain ⟨r, sr, hr⟩ := exists_between real_lt
  have pos := ENNReal.toReal_nonneg.trans_lt sr
  have sr' : s < ENNReal.ofReal r := (ENNReal.lt_ofReal_iff_toReal_lt finite).mpr sr
  refine ⟨r, pos, hr, eventually_atTop.mp ?_⟩
  change ∀ᶠ k : ℕ in atTop, ∀ n ∈ Set.Iic N,
      ∀ (Γ : StableMulticurve F n) (i : Fin n), (∑ j, (Γ.matrix ^ k) i j) < r ^ k
  apply (eventually_all_finite (Set.finite_Iic N)).mpr
  intro n hn
  have ev : ∀ᶠ k : ℕ in atTop, ∀ A ∈ Set.range (fun Γ : StableMulticurve F n => Γ.matrix),
      ∀ i, (∑ j, (A ^ k) i j) < r ^ k := by
    apply (eventually_all_finite (F.finite_matrices n)).mpr
    rintro _ ⟨Γ, rfl⟩
    exact NonnegativeMatrix.eventually_row_sum_lt_pow pos ((bound n hn Γ).trans_lt sr')
  exact ev.mono fun _ hk Γ => hk _ ⟨Γ, rfl⟩

/-- In particular any prescribed positive tolerance works for all sufficiently
large powers, uniformly under the same bound on the number of curves. -/
theorem uniform_power_row_sum_lt (N : ℕ) (h : ¬ HasObstruction F) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n ≤ N, ∀ (Γ : StableMulticurve F n) (i : Fin n),
      (∑ j, (Γ.matrix ^ k) i j) < ε := by
  obtain ⟨r, pos, hr, K, bound⟩ := F.uniform_power_decay N h
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le hr).eventually (gt_mem_nhds hε)
  apply eventually_atTop.mp
  filter_upwards [small, eventually_ge_atTop K] with k hk hk'
  exact fun n hn Γ i => (bound k hk' n hn Γ i).trans hk

/-- A common finite row-sum test for each size bound characterizes the
absence of obstructions. -/
theorem noObstruction_iff_common_power :
    ¬ HasObstruction F ↔ ∀ N : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ n ≤ N,
      ∀ (Γ : StableMulticurve F n) (i : Fin n), (∑ j, (Γ.matrix ^ k) i j) < 1 := by
  constructor
  · intro h N
    obtain ⟨K, bound⟩ := F.uniform_power_row_sum_lt N h (show (0 : ℝ) < 1 from zero_lt_one)
    exact ⟨K + 1, Nat.succ_pos _, bound _ (Nat.le_succ _)⟩
  · intro h
    apply (noObstruction_iff F).mpr
    intro n Γ
    obtain ⟨k, pos, bound⟩ := h n
    exact Γ.radius_lt_one_iff_power.mpr ⟨k, pos, bound n le_rfl Γ⟩

end ThurstonMap
end Thurston
