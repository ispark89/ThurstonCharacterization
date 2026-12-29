/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.DualTest

@[expose] public section
/-! # Strong-type duality for the actual Beurling multiplier.
The truncated tests give an Lᵖ bound even before Lᵖ membership
of the output is known. -/
open MeasureTheory Set Filter Topology Complex
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

theorem dualNorm_le_of_pair (H : PlaneLp 2) {p q : ℝ} (hp : 2 < p)
    (hpq : p.HolderConjugate q) (M : ℝ≥0∞)
    (bound : ∀ G : PlaneLp 2, MemLp G (ENNReal.ofReal q) volume →
      ENNReal.ofReal ‖bilinearL2 H G‖ ≤ M * eLpNorm G (ENNReal.ofReal q) volume) :
    eLpNorm H (ENNReal.ofReal p) volume ≤ M := by
  have hq := hpq.symm.lt
  have ex := hpq.sub_one_mul_conj
  have pn := hpq.one_div_nonneg
  have qn := hpq.symm.one_div_nonneg
  have hsum : 1/p+1/q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
  have each (n : ℕ) : dualMoment H p n ≤ M^p := by
    let A := dualMoment H p n
    have fin := dualMoment_finite H hp n
    have b := bound (dualTest H hp n) (dualTest_memLp H hp hq ex n)
    rw [dualTest_pair_moment H hp n,dualTest_eLpNorm H hp hq ex] at b
    change A ≤ M*A^(1/q) at b
    by_cases hz : A = 0
    · change A ≤ _
      simp [hz]
    · have ee : A = A^(1/p)*A^(1/q) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ pn qn,hsum,ENNReal.rpow_one]
      have root : A^(1/p) ≤ M :=
        (ENNReal.mul_le_mul_iff_left ((ENNReal.rpow_eq_zero_iff_of_pos hpq.symm.one_div_pos).not.mpr hz)
          (ENNReal.rpow_lt_top_of_nonneg qn fin).ne).mp (ee ▸ b)
      calc
        A = (A^(1/p))^p := by rw [one_div,ENNReal.rpow_inv_rpow hpq.ne_zero]
        _ ≤ _ := ENNReal.rpow_le_rpow root hpq.nonneg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos)
    ENNReal.ofReal_ne_top (Lp.stronglyMeasurable H).aestronglyMeasurable,ENNReal.toReal_ofReal hpq.nonneg,
    dualMoment_iSup H hp]
  calc
    _ ≤ (M^p)^(1/p) := ENNReal.rpow_le_rpow (iSup_le each) pn
    _ = _ := by rw [one_div,ENNReal.rpow_rpow_inv hpq.ne_zero]

theorem bilinearL2_holder (f g : PlaneLp 2) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ENNReal.ofReal ‖bilinearL2 f g‖ ≤
      eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume := by
  rw [bilinearL2_integral]
  have hi := (Lp.memLp f).integrable_mul (Lp.memLp g)
  change Integrable (fun z => f z * g z) volume at hi
  calc
    _ ≤ ENNReal.ofReal (∫ z, ‖f z * g z‖) :=
      ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    _ = ∫⁻ z, ‖f z‖ₑ * ‖g z‖ₑ := by
      rw [ofReal_integral_norm_eq_lintegral_eNorm hi]
      simp_rw [eNorm_mul]
    _ ≤ _ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos)
        ENNReal.ofReal_ne_top (Lp.stronglyMeasurable f).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos)
        ENNReal.ofReal_ne_top (Lp.stronglyMeasurable g).aestronglyMeasurable,
        ENNReal.toReal_ofReal hpq.nonneg,ENNReal.toReal_ofReal hpq.symm.nonneg]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
        (Lp.stronglyMeasurable f).measurable.eNorm.aemeasurable
        (Lp.stronglyMeasurable g).measurable.eNorm.aemeasurable

theorem beurling_eLpNorm_above_two (F : PlaneLp 2) {p q : ℝ} (hp : 2 < p)
    (hpq : p.HolderConjugate q) :
    eLpNorm (beurlingL2 F) (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (marcinkiewiczConstant q))^(1/q) * eLpNorm F (ENNReal.ofReal p) volume := by
  have hq : q < 2 := by
    rw [hpq.conjugate_eq,div_lt_iff₀ (by linarith : 0 < p-1)]
    linarith
  apply dualNorm_le_of_pair (beurlingL2 F) hp hpq
  intro G _
  rw [beurling_pair_symmetry]
  calc
    _ ≤ eLpNorm F (ENNReal.ofReal p) volume *
      eLpNorm (beurlingL2 G) (ENNReal.ofReal q) volume := bilinearL2_holder F _ hpq
    _ ≤ eLpNorm F (ENNReal.ofReal p) volume *
      ((ENNReal.ofReal (marcinkiewiczConstant q))^(1/q) * eLpNorm G (ENNReal.ofReal q) volume) := by
        gcongr
        exact beurling_eLpNorm_below_two G hpq.symm.lt hq
    _ = _ := by ac_rfl

theorem beurling_memLp_above_two (F : PlaneLp 2) {p q : ℝ} (hp : 2 < p)
    (hpq : p.HolderConjugate q) (hf : MemLp F (ENNReal.ofReal p) volume) :
    MemLp (beurlingL2 F) (ENNReal.ofReal p) volume := by
  apply (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos)).mpr
  exact (beurling_eLpNorm_above_two F hp hpq).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hpq.symm.one_div_nonneg ENNReal.ofReal_ne_top)
      hf.eLpNorm_lt_top)

def beurlingFourConstant : ℝ := (marcinkiewiczConstant (4/3))^(3/4:ℝ)

theorem beurlingFourConstant_nonneg : 0 ≤ beurlingFourConstant :=
  Real.rpow_nonneg (marcinkiewiczConstant_nonneg (by norm_num) (by norm_num)) _

theorem holder_four_fourThirds : (4:ℝ).HolderConjugate (4/3) := by
  rw [Real.holderConjugate_iff]
  norm_num

theorem beurling_eLpNorm_four (F : PlaneLp 2) :
    eLpNorm (beurlingL2 F) 4 volume ≤ ENNReal.ofReal beurlingFourConstant * eLpNorm F 4 volume := by
  have h := beurling_eLpNorm_above_two F (by norm_num : (2:ℝ)<4) holder_four_fourThirds
  rw [show ENNReal.ofReal (4:ℝ) = 4 by norm_num,
    show (1:ℝ)/(4/3)=3/4 by norm_num,ENNReal.ofReal_rpow_of_nonneg
      (marcinkiewiczConstant_nonneg (by norm_num) (by norm_num)) (by norm_num)] at h
  exact h

end Quasiconformal.AhlforsBers
end
