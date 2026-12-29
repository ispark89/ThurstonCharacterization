/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.StrongDuality

@[expose] public section
/-! # Remove the endpoint hypothesis from finite-matrix interpolation.
Use the concrete L⁴ duality bound and exact disjoint-partition moments. -/
open MeasureTheory Set Filter Topology Complex
open scoped ENNReal BigOperators
noncomputable section
namespace Quasiconformal.AhlforsBers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem FiniteAtoms.moment_pointwise_rpow (P : FiniteAtoms ι) (x : ι → ℂ)
    {p : ℝ} (hp : 0 < p) (z : ℂ) :
    ‖∑ i, (P.atom i).indicator (fun _ => x i) z‖^p =
      ∑ i, (P.atom i).indicator (fun _ => ‖x i‖^p) z := by
  classical
  by_cases hz : ∃ i, z ∈ P.atom i
  · obtain ⟨i,hi⟩ := hz
    have no (j : ι) (hj : j ≠ i) : z ∉ P.atom j := fun h =>
      Set.disjoint_left.mp (P.disjoint hj) h hi
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj; simp [no j hj]
    · simp
    · intro j _ hj; simp [no j hj]
    · simp
  · push Not at hz
    simp [hz,Real.zero_rpow hp.ne']

theorem FiniteAtoms.vector_moment (P : FiniteAtoms ι) (x : ι → ℂ) {p : ℝ} (hp : 0 < p) :
    (∫⁻ z, ‖P.vector x z‖ₑ^p) = ENNReal.ofReal (weightedMoment P.weight p x) := by
  classical
  let G (z : ℂ) := ∑ i, (P.atom i).indicator (fun _ => ‖x i‖^p) z
  have e : (fun z => ‖P.vector x z‖^p) =ᵐ[volume] G := by
    filter_upwards [P.vector_ae x] with z hz
    rw [hz]
    exact P.moment_pointwise_rpow x hp z
  have hi (i : ι) : Integrable ((P.atom i).indicator (fun _ : ℂ => ‖x i‖^p)) volume :=
    (integrable_indicator_iff (P.measurable i)).mpr (integrableOn_const (P.finite i))
  have hG : Integrable G volume := integrable_finsetSum _ (fun i _ => hi i)
  have h := hG.congr e.symm
  simp_rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  rw [integral_congr_ae e]
  unfold G
  rw [integral_finsetSum _ (fun i _ => hi i)]
  unfold weightedMoment FiniteAtoms.weight
  simp only [integral_indicator_const _ (P.measurable _),smul_eq_mul]

theorem FiniteAtoms.vector_eLpNorm (P : FiniteAtoms ι) (x : ι → ℂ) {p : ℝ} (hp : 0 < p) :
    eLpNorm (P.vector x) (ENNReal.ofReal p) volume = (ENNReal.ofReal (weightedMoment P.weight p x))^(1/p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top (Lp.stronglyMeasurable (P.vector x)).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,P.vector_moment x hp]

theorem FiniteAtoms.vector_norm_le_one (P : FiniteAtoms ι) (x : ι → ℂ)
    {p : ℝ} (hp : 0 < p) (hx : weightedMoment P.weight p x ≤ 1) :
    eLpNorm (P.vector x) (ENNReal.ofReal p) volume ≤ 1 := by
  rw [P.vector_eLpNorm x hp]
  exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) (by positivity : 0 ≤ 1/p)).trans_eq (by simp)

theorem beurlingMatrix_L4_bound (P : FiniteAtoms ι) (Q : FiniteAtoms κ)
    (x : ι → ℂ) (y : κ → ℂ)
    (hx : weightedMoment P.weight 4 x ≤ 1)
    (hy : weightedMoment Q.weight (4/3) y ≤ 1) :
    ‖matrixForm (beurlingMatrix P Q) x y‖ ≤ beurlingFourConstant := by
  rw [beurlingMatrix_form]
  apply (ENNReal.ofReal_le_ofReal_iff beurlingFourConstant_nonneg).mp
  have u := P.vector_norm_le_one x (by norm_num : 0 < (4:ℝ)) hx
  have v := Q.vector_norm_le_one y (by norm_num : 0 < (4:ℝ)/3) hy
  rw [show ENNReal.ofReal (4:ℝ) = 4 by norm_num] at u
  calc
    _ ≤ eLpNorm (beurlingL2 (P.vector x)) (ENNReal.ofReal 4) volume *
      eLpNorm (Q.vector y) (ENNReal.ofReal (4/3)) volume :=
      bilinearL2_holder _ _ holder_four_fourThirds
    _ ≤ (ENNReal.ofReal beurlingFourConstant * eLpNorm (P.vector x) 4 volume) *
      eLpNorm (Q.vector y) (ENNReal.ofReal (4/3)) volume := by
        rw [show ENNReal.ofReal (4:ℝ) = 4 by norm_num]
        gcongr
        exact beurling_eLpNorm_four _
    _ ≤ _ := by
      calc
        _ ≤ (ENNReal.ofReal beurlingFourConstant * 1)*1 := by gcongr
        _ = _ := by simp

theorem beurlingMatrix_sharp_bound (P : FiniteAtoms ι) (Q : FiniteAtoms κ)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (x : ι → ℂ) (y : κ → ℂ)
    (hx : weightedMoment P.weight (interpP θ) x ≤ 1)
    (hy : weightedMoment Q.weight (interpQ θ) y ≤ 1) :
    ‖matrixForm (beurlingMatrix P Q) x y‖ ≤ beurlingFourConstant^θ :=
  beurlingMatrix_interpolate P Q hθ (beurlingMatrix_L4_bound P Q) x y hx hy

theorem interp_holderConjugate {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    (interpP θ).HolderConjugate (interpQ θ) := by
  have hp : 0 < 2-θ := by linarith [hθ.2]
  have hq : 0 < 2+θ := by linarith [hθ.1]
  rw [Real.holderConjugate_iff]
  constructor
  · unfold interpP
    rw [lt_div_iff₀ hp]
    linarith [hθ.2,hθ.1]
  · unfold interpP interpQ
    rw [inv_div,inv_div]
    ring

theorem beurlingFourConstant_pos : 0 < beurlingFourConstant := by
  unfold beurlingFourConstant marcinkiewiczConstant
  have h := weakTypeConstant_nonneg
  positivity

theorem exists_sharp_interp_contraction (k : ℝ) (hk : k < 1) :
    ∃ θ : ℝ, θ ∈ Ioo 0 1 ∧ 2 < interpP θ ∧ k*beurlingFourConstant^θ < 1 :=
  exists_interp_contraction k beurlingFourConstant hk beurlingFourConstant_pos

end Quasiconformal.AhlforsBers
end
