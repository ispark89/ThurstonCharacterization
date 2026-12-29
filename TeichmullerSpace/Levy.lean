/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Obstruction
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Spectral tests for a Thurston matrix and the obstruction from a Levy cycle

The two tests do not assume irreducibility. The proof uses a finite geometric
sum for the contracting weights, and the absolute values of a complex
eigenvector for the expanding weights.
-/

open Matrix Filter Topology
open scoped Matrix.Norms.Operator NNReal ENNReal
namespace Thurston

namespace NonnegativeMatrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- A power has row sums strictly below one if the spectral radius is below one. -/
theorem exists_power_row_sum_lt_one
    (hr : spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) < 1) :
    ∃ k : ℕ, 0 < k ∧ ∀ i, ((A ^ k) *ᵥ (1 : ι → ℝ)) i < 1 := by
  let C := A.map (algebraMap ℝ ℂ)
  have hg := (spectrum.gelfand_formula C).eventually (gt_mem_nhds hr)
  obtain ⟨k, hk, hp⟩ := (hg.and (eventually_gt_atTop 0)).exists
  have hnorm : ‖C ^ k‖₊ < 1 := by
    apply ENNReal.coe_lt_one_iff.mp
    by_contra! h
    exact (not_lt_of_ge (ENNReal.one_le_rpow h (show (0 : ℝ) < 1 / (k : ℝ) by positivity))) hk
  unfold C at hnorm
  rw [← Matrix.map_pow, Matrix.linfty_opNNNorm_def] at hnorm
  refine ⟨k, hp, fun i => ?_⟩
  have row := (Finset.sup_lt_iff (show (⊥ : ℝ≥0) < 1 from zero_lt_one)).mp hnorm i
    (Finset.mem_univ _)
  have row' := NNReal.coe_lt_coe.mpr row
  rw [NNReal.coe_sum, NNReal.coe_one] at row'
  apply lt_of_le_of_lt _ row'
  apply Finset.sum_le_sum
  intro j _
  change (A ^ k) i j * 1 ≤ (‖((A ^ k) i j : ℂ)‖₊ : ℝ)
  rw [mul_one, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  exact le_abs_self _

/-- A single power with row sums below one yields contracting weights
by taking row sums of a finite geometric sum. -/
theorem weights_of_power (hA : ∀ i j, 0 ≤ A i j) {k : ℕ} (hk : 0 < k)
    (bound : ∀ i, ((A ^ k) *ᵥ (1 : ι → ℝ)) i < 1) :
    ∃ v : ι → ℝ, (∀ i, 1 ≤ v i) ∧ ∀ i, (A *ᵥ v) i < v i := by
  let B := ∑ j ∈ Finset.range k, A ^ j
  let v := B *ᵥ (1 : ι → ℝ)
  refine ⟨v, ?_, ?_⟩
  · intro i
    have nonneg (j : ℕ) : 0 ≤ ((A ^ j) *ᵥ (1 : ι → ℝ)) i :=
      Finset.sum_nonneg fun t _ => mul_nonneg (Matrix.pow_apply_nonneg hA j i t) zero_le_one
    unfold v B
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    have h := Finset.single_le_sum (f := fun j => ((A ^ j) *ᵥ (1 : ι → ℝ)) i)
      (fun j _ => nonneg j) (Finset.mem_range.mpr hk)
    simpa only [pow_zero, Matrix.one_mulVec, Pi.one_apply] using h
  · intro i
    have id : (A *ᵥ v) - v = ((A ^ k) *ᵥ (1 : ι → ℝ)) - 1 := by
      unfold v B
      rw [Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, ← sub_one_mul, mul_geom_sum,
        Matrix.sub_mulVec, Matrix.one_mulVec]
    have he := congrFun id i
    rw [Pi.sub_apply, Pi.sub_apply, Pi.one_apply] at he
    exact sub_neg.mp (he.trans_lt (sub_neg.mpr (bound i)))

theorem exists_strict_weights (hA : ∀ i j, 0 ≤ A i j)
    (hr : spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) < 1) :
    ∃ v : ι → ℝ, (∀ i, 1 ≤ v i) ∧ ∀ i, (A *ᵥ v) i < v i := by
  obtain ⟨_, hk, bound⟩ := exists_power_row_sum_lt_one hr
  exact weights_of_power hA hk bound

/-- Absolute values of an eigenvector for a peripheral eigenvalue give
a nonzero, nonnegative vector that does not decrease under A. -/
theorem exists_expanding_weights [Nonempty ι] (hA : ∀ i j, 0 ≤ A i j)
    (hr : 1 ≤ spectralRadius ℂ (A.map (algebraMap ℝ ℂ))) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧ ∀ i, u i ≤ (A *ᵥ u) i := by
  let C := A.map (algebraMap ℝ ℂ)
  obtain ⟨z, hz, rz⟩ := spectrum.exists_eNorm_eq_spectralRadius C
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have nz : 1 ≤ ‖z‖ := by
    have h : (1 : ℝ≥0∞) ≤ ↑‖z‖₊ := hr.trans_eq rz.symm
    exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp h)
  refine ⟨fun i => ‖w i‖, fun _ => norm_nonneg _, ?_, fun i => ?_⟩
  · intro he
    apply hw.2
    exact funext fun i => norm_eq_zero.mp (congrFun he i)
  · have hi : (C *ᵥ w) i = z * w i := congrFun hw.apply_eq_smul i
    calc
      ‖w i‖ ≤ ‖z‖ * ‖w i‖ := le_mul_of_one_le_left (norm_nonneg _) nz
      _ = ‖(C *ᵥ w) i‖ := by rw [hi, norm_mul]
      _ ≤ ∑ j, ‖C i j * w j‖ := norm_sum_le _ _
      _ = (A *ᵥ fun j => ‖w j‖) i := by
        apply Finset.sum_congr rfl
        intro j _
        change ‖(A i j : ℂ) * w j‖ = A i j * ‖w j‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA i j)]

omit [DecidableEq ι] in
/-- Compare the two weight vectors where the ratio u/v is largest. -/
theorem incompatible (hA : ∀ i j, 0 ≤ A i j)
    {v u : ι → ℝ} (hv : ∀ i, 0 < v i) (hd : ∀ i, (A *ᵥ v) i < v i)
    (hu : ∀ i, 0 ≤ u i) (hne : u ≠ 0) (he : ∀ i, u i ≤ (A *ᵥ u) i) : False := by
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
  have hpos : 0 < u b := lt_of_le_of_ne (hu b) (Ne.symm hb)
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => u j / v j)
    ⟨b, Finset.mem_univ _⟩
  let r := u i / v i
  have hr : 0 < r := (div_pos hpos (hv b)).trans_le (hi b (Finset.mem_univ _))
  have hu' (j : ι) : u j ≤ r * v j := (div_le_iff₀ (hv j)).mp (hi j (Finset.mem_univ _))
  apply lt_irrefl (u i)
  calc
    u i ≤ (A *ᵥ u) i := he i
    _ ≤ ∑ j, r * (A i j * v j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_left_comm r]
      exact mul_le_mul_of_nonneg_left (hu' j) (hA i j)
    _ = r * (A *ᵥ v) i := (Finset.mul_sum _ _ _).symm
    _ < r * v i := mul_lt_mul_of_pos_left (hd i) hr
    _ = u i := div_mul_cancel₀ _ (hv i).ne'

theorem radius_lt_one_iff [Nonempty ι] (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) < 1 ↔
      ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (A *ᵥ v) i < v i := by
  constructor
  · intro hr
    obtain ⟨v, hv, hd⟩ := exists_strict_weights hA hr
    exact ⟨v, fun i => zero_lt_one.trans_le (hv i), hd⟩
  · rintro ⟨v, hv, hd⟩
    by_contra! h
    obtain ⟨u, hu, hn, he⟩ := exists_expanding_weights hA h
    exact incompatible hA hv hd hu hn he

theorem one_le_radius_iff [Nonempty ι] (hA : ∀ i j, 0 ≤ A i j) :
    1 ≤ spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) ↔
      ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧ ∀ i, u i ≤ (A *ᵥ u) i := by
  refine ⟨exists_expanding_weights hA, ?_⟩
  rintro ⟨u, hu, hn, he⟩
  by_contra! hr
  obtain ⟨v, hv, hd⟩ := (radius_lt_one_iff hA).mp hr
  exact incompatible hA hv hd hu hn he

end NonnegativeMatrix

open Surface
variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S] {F : ThurstonMap S} {n : ℕ}

namespace StableMulticurve
variable (Γ : StableMulticurve F n)

theorem radius_lt_one_iff : Γ.radius < 1 ↔
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (Γ.matrix *ᵥ v) i < v i := by
  let := Fin.pos_iff_nonempty.mp Γ.nonempty
  exact NonnegativeMatrix.radius_lt_one_iff Γ.matrix_nonneg

theorem one_le_radius_iff : 1 ≤ Γ.radius ↔
    ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧ ∀ i, u i ≤ (Γ.matrix *ᵥ u) i := by
  let := Fin.pos_iff_nonempty.mp Γ.nonempty
  exact NonnegativeMatrix.one_le_radius_iff Γ.matrix_nonneg

/-- The jth curve has a degree-one component isotopic to the ith curve. -/
def LevyEdge (j i : Fin n) : Prop :=
  ∃ D ∈ Γ.lifts j, CurveIsotopic F.P D (Γ.curve i) ∧ Γ.degree j D = 1

/-- A cycle inside the given stable multicurve. The cycle as a subfamily need
not itself be stable. A cycle of length one is allowed. -/
def HasLevyCycle : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ t : Fin k ↪ Fin n, ∀ j, Γ.LevyEdge (t j) (t (finRotate k j))

theorem levyEdge_le_matrix {i j : Fin n} (h : Γ.LevyEdge j i) : 1 ≤ Γ.matrix i j := by
  classical
  obtain ⟨D, hD, he, hd⟩ := h
  let t := (Γ.lifts j).filter (fun B => CurveIsotopic F.P B (Γ.curve i))
  have ha : D ∈ t := Finset.mem_filter.mpr ⟨hD, he⟩
  have hb := Finset.single_le_sum (f := fun B => (1 : ℝ) / (Γ.degree j B : ℝ))
    (fun _ _ => by positivity) ha
  rw [hd, Nat.cast_one, div_one] at hb
  exact hb

/-- A degree-one lift forces strict growth of a contracting weight v
when passing from the original curve j to its preimage component i. -/
theorem levyEdge_lt {v : Fin n → ℝ} (hv : ∀ i, 0 < v i)
    (hd : ∀ i, (Γ.matrix *ᵥ v) i < v i)
    {i j : Fin n} (h : Γ.LevyEdge j i) : v j < v i := by
  calc
    v j ≤ Γ.matrix i j * v j := le_mul_of_one_le_left (hv j).le (Γ.levyEdge_le_matrix h)
    _ ≤ (Γ.matrix *ᵥ v) i := Finset.single_le_sum (f := fun b => Γ.matrix i b * v b)
      (fun b _ => mul_nonneg (Γ.matrix_nonneg i b) (hv b).le) (Finset.mem_univ j)
    _ < v i := hd i

theorem one_le_radius_of_levyCycle (h : Γ.HasLevyCycle) : 1 ≤ Γ.radius := by
  by_contra! hr
  obtain ⟨v, hv, hd⟩ := Γ.radius_lt_one_iff.mp hr
  obtain ⟨k, hk, t, ht⟩ := h
  let := Fin.pos_iff_nonempty.mp hk
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun j => v (t j)) Finset.univ_nonempty
  exact not_lt_of_ge (hj (finRotate k j) (Finset.mem_univ _))
    (Γ.levyEdge_lt hv hd (ht j))

theorem obstruction_of_levyCycle (h : Γ.HasLevyCycle) : HasObstruction F :=
  ⟨n, Γ, Γ.one_le_radius_of_levyCycle h⟩

theorem obstruction_of_degree_one_return {j : Fin n} (h : Γ.LevyEdge j j) :
    HasObstruction F := by
  refine ⟨n, Γ, le_of_not_gt fun hr => ?_⟩
  obtain ⟨v, hv, hd⟩ := Γ.radius_lt_one_iff.mp hr
  exact lt_irrefl _ (Γ.levyEdge_lt hv hd h)

end StableMulticurve

theorem noObstruction_iff_strict_weights (F : ThurstonMap S) :
    ¬ HasObstruction F ↔ ∀ (n : ℕ) (Γ : StableMulticurve F n),
      ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (Γ.matrix *ᵥ v) i < v i := by
  rw [noObstruction_iff]
  exact forall_congr' fun _ => forall_congr' fun Γ => Γ.radius_lt_one_iff

theorem hasObstruction_iff_expanding_weights (F : ThurstonMap S) :
    HasObstruction F ↔ ∃ (n : ℕ) (Γ : StableMulticurve F n),
      ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧ ∀ i, u i ≤ (Γ.matrix *ᵥ u) i :=
  exists_congr fun _ => exists_congr fun Γ => Γ.one_le_radius_iff

end Thurston
