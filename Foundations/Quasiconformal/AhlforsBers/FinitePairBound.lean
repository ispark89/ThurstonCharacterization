/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.SharpInterpolation

@[expose] public section
/-! # Homogeneous interpolated pairing estimate on arbitrary finite atoms. -/
open MeasureTheory Set Filter Topology Complex
open scoped ENNReal BigOperators
noncomputable section
namespace Quasiconformal.AhlforsBers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem FiniteAtoms.weightedMoment_nonneg (P : FiniteAtoms ι) (x : ι → ℂ) (p : ℝ) :
    0 ≤ weightedMoment P.weight p x := by
  unfold weightedMoment FiniteAtoms.weight
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)

theorem weightedMoment_scale (w : ι → ℝ) (p : ℝ) (x : ι → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    weightedMoment w p (fun i => (a:ℂ)*x i) = a^p * weightedMoment w p x := by
  unfold weightedMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,Real.mul_rpow ha (norm_nonneg _)]
  ring

theorem matrixForm_scale (A : ι → κ → ℂ) (x : ι → ℂ) (y : κ → ℂ) (a b : ℂ) :
    matrixForm A (fun i => a*x i) (fun j => b*y j) = (a*b)*matrixForm A x y := by
  unfold matrixForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem FiniteAtoms.normalized_moment_le (P : FiniteAtoms ι) (x : ι → ℂ)
    {p : ℝ} (hp : 0 < p) {R : ℝ} (hR : 0 < R)
    (h : (weightedMoment P.weight p x)^(1/p) ≤ R) :
    weightedMoment P.weight p (fun i => ((R⁻¹:ℝ):ℂ)*x i) ≤ 1 := by
  have nn := P.weightedMoment_nonneg x p
  have rn : 0 ≤ (weightedMoment P.weight p x)^(1/p) := Real.rpow_nonneg nn _
  rw [weightedMoment_scale _ _ _ (inv_nonneg.mpr hR.le)]
  have e : ((weightedMoment P.weight p x)^(1/p))^p = weightedMoment P.weight p x := by
    rw [← Real.rpow_mul nn,one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one]
  rw [← e,← Real.mul_rpow (inv_nonneg.mpr hR.le) rn]
  have b : R⁻¹ * (weightedMoment P.weight p x)^(1/p) ≤ 1 := by
    rw [← div_eq_inv_mul]
    exact (div_le_one hR).mpr h
  exact (Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hR.le) rn) b hp.le).trans_eq (Real.one_rpow _)

theorem beurlingMatrix_full_bound (P : FiniteAtoms ι) (Q : FiniteAtoms κ)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (x : ι → ℂ) (y : κ → ℂ) :
    ‖matrixForm (beurlingMatrix P Q) x y‖ ≤
      beurlingFourConstant^θ *
      ((weightedMoment P.weight (interpP θ) x)^(1/interpP θ) *
       (weightedMoment Q.weight (interpQ θ) y)^(1/interpQ θ)) := by
  let p := interpP θ
  let q := interpQ θ
  let r := (weightedMoment P.weight p x)^(1/p)
  let s := (weightedMoment Q.weight q y)^(1/q)
  have hpq := interp_holderConjugate hθ
  have rn : 0 ≤ r := Real.rpow_nonneg (P.weightedMoment_nonneg x p) _
  have sn : 0 ≤ s := Real.rpow_nonneg (Q.weightedMoment_nonneg y q) _
  have e (ε : ℝ) (hε : 0 < ε) :
      ‖matrixForm (beurlingMatrix P Q) x y‖ ≤ beurlingFourConstant^θ * ((r+ε)*(s+ε)) := by
    let R := r+ε
    let S := s+ε
    have Rp : 0 < R := add_pos_of_nonneg_of_pos rn hε
    have Sp : 0 < S := add_pos_of_nonneg_of_pos sn hε
    have hx := P.normalized_moment_le x hpq.pos Rp (show r ≤ R by dsimp [R]; linarith)
    have hy := Q.normalized_moment_le y hpq.symm.pos Sp (show s ≤ S by dsimp [S]; linarith)
    have b := beurlingMatrix_sharp_bound P Q hθ _ _ hx hy
    rw [matrixForm_scale,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr Rp.le),Real.norm_of_nonneg (inv_nonneg.mpr Sp.le),
      ← mul_inv,← div_eq_inv_mul] at b
    exact (div_le_iff₀ (mul_pos Rp Sp)).mp b
  have ct : Continuous (fun ε : ℝ => beurlingFourConstant^θ * ((r+ε)*(s+ε))) := by fun_prop
  have lim := (ct.continuousAt (x := (0:ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have ev : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ‖matrixForm (beurlingMatrix P Q) x y‖ ≤ beurlingFourConstant^θ * ((r+ε)*(s+ε)) :=
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioi 0 from self_mem_nhdsWithin).mono fun ε he => e ε he
  simpa only [add_zero] using ge_of_tendsto lim ev

theorem finiteAtom_pair_bound (P : FiniteAtoms ι) (Q : FiniteAtoms κ)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (x : ι → ℂ) (y : κ → ℂ) :
    ENNReal.ofReal ‖bilinearL2 (beurlingL2 (P.vector x)) (Q.vector y)‖ ≤
      ENNReal.ofReal (beurlingFourConstant^θ) *
        (eLpNorm (P.vector x) (ENNReal.ofReal (interpP θ)) volume *
          eLpNorm (Q.vector y) (ENNReal.ofReal (interpQ θ)) volume) := by
  have hpq := interp_holderConjugate hθ
  rw [← beurlingMatrix_form,P.vector_eLpNorm x hpq.pos,Q.vector_eLpNorm y hpq.symm.pos,
    ENNReal.ofReal_rpow_of_nonneg (P.weightedMoment_nonneg x _) hpq.one_div_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (Q.weightedMoment_nonneg y _) hpq.symm.one_div_nonneg,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (P.weightedMoment_nonneg x _) _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg beurlingFourConstant_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (beurlingMatrix_full_bound P Q hθ x y)

end Quasiconformal.AhlforsBers
end
