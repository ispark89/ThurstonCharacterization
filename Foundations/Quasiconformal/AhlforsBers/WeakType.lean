/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.CZBad

@[expose] public section
/-! # Weak (1,1) estimate for the concrete L² Beurling multiplier. -/
open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal BigOperators
noncomputable section
namespace Quasiconformal.AhlforsBers

def weakTypeConstant : ℝ := 2*(116 + 2*(kernelHormanderConstant / Real.pi))

theorem weakTypeConstant_nonneg : 0 ≤ weakTypeConstant := by
  unfold weakTypeConstant
  positivity [kernelHormanderConstant_nonneg, Real.pi_pos]

theorem beurling_weakType_doubled (F : PlaneLp 2) (hF : Integrable F) {t : ℝ} (ht : 0 < t) :
    (volume : Measure ℂ) {z | ENNReal.ofReal t + ENNReal.ofReal t ≤ ‖beurlingL2 F z‖ₑ} ≤
      ENNReal.ofReal ((116 + 2*(kernelHormanderConstant / Real.pi)) * (∫ z, ‖F z‖)/t) := by
  let f := ⇑F
  have hm : Measurable f := (Lp.stronglyMeasurable F).measurable
  have hf2 : MemLp f 2 volume := Lp.memLp F
  obtain ⟨P⟩ := exists_criticalCells (h := fun z => ‖f z‖) (fun _ => norm_nonneg _) hF.norm ht
  let g := P.goodLp hm hF ht
  let B := hf2.toLp f - g
  let b := P.atomLp hm hF hf2 ht
  let R := fun i => 5*P.r i
  let M := ∫ z, ‖f z‖
  let C := kernelHormanderConstant / Real.pi
  have Mnn : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have Cnn : 0 ≤ C := div_nonneg kernelHormanderConstant_nonneg Real.pi_pos.le
  have mass : (∫⁻ z, ‖f z‖ₑ) = ENNReal.ofReal M :=
    (ofReal_integral_norm_eq_lintegral_eNorm hF).symm
  have total : g+B = F := by
    unfold B
    calc
      _ = hf2.toLp f := by abel
      _ = F := Lp.toLp_coeFn F hf2
  have bound := beurling_decomposition_level_bound_allRadii P.c R b
    (P.atomLp_support hm hF hf2 ht) (P.atomLp_zeroMean hm hF hf2 ht) g B
    (P.atomLp_partial_sum_tendsto hm hF hf2 ht)
    (t := ENNReal.ofReal t) (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  rw [total] at bound
  have area : volume (doubledDisks P.c R) ≤ ENNReal.ofReal (100*M/t) := by
    have h := P.exceptional_mass_bound (fun _ => norm_nonneg _) hF.norm ht
    change volume (doubledDisks P.c R) ≤ 100*(∫⁻ z, ENNReal.ofReal ‖f z‖)/ENNReal.ofReal t at h
    rw [← ofReal_integral_eq_lintegral_ofReal hF.norm (Eventually.of_forall fun _ => norm_nonneg _),
      show (100:ℝ≥0∞) = ENNReal.ofReal 100 by norm_num,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (100:ℝ)),
      ← ENNReal.ofReal_div_of_pos ht] at h
    exact h
  have good : ENNReal.ofReal (‖g‖^2)/(ENNReal.ofReal t)^2 ≤ ENNReal.ofReal (16*M/t) := by
    rw [← ENNReal.ofReal_pow ht.le,← ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht)]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
    calc
      _ ≤ (16*t)*M := P.goodLp_energy hm hF ht
      _ = (16*M/t)*t^2 := by field_simp
  have bad : (ENNReal.ofReal C * ∑' i, ENNReal.ofReal (atomL1 (P.c i) (R i) (b i)))/ENNReal.ofReal t ≤
      ENNReal.ofReal (2*C*M/t) := by
    have h := P.atomLp_mass_le hm hF hf2 ht
    rw [mass,show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))] at h
    calc
      _ ≤ (ENNReal.ofReal C * ENNReal.ofReal (2*M))/ENNReal.ofReal t := by
        exact ENNReal.div_le_div (mul_le_mul_right h _) le_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul Cnn,← ENNReal.ofReal_div_of_pos ht]; ring_nf
  calc
    _ ≤ _ := bound
    _ ≤ ENNReal.ofReal (100*M/t) + ENNReal.ofReal (16*M/t) + ENNReal.ofReal (2*C*M/t) :=
      add_le_add (add_le_add area good) bad
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 100*M/t) (by positivity : 0 ≤ 16*M/t),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ 100*M/t+16*M/t) (by positivity : 0 ≤ 2*C*M/t)]
      congr 1
      ring

/-- Weak type (1,1) on L¹ ∩ L², with no decomposition hypothesis. -/
theorem beurling_weakType (F : PlaneLp 2) (hF : Integrable F) {s : ℝ} (hs : 0 < s) :
    (volume : Measure ℂ) {z | ENNReal.ofReal s ≤ ‖beurlingL2 F z‖ₑ} ≤
      ENNReal.ofReal (weakTypeConstant * (∫ z, ‖F z‖)/s) := by
  have ht : 0 < s/2 := by positivity
  have h := beurling_weakType_doubled F hF ht
  rw [← ENNReal.ofReal_add ht.le ht.le,show s/2+s/2=s by ring] at h
  refine h.trans_eq ?_
  congr 1
  unfold weakTypeConstant
  ring

end Quasiconformal.AhlforsBers
end
