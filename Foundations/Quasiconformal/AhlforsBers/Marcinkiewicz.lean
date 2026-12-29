/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.TailIntegration

@[expose] public section
/-! # Strong-type moment bound below exponent two. -/
open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

theorem beurling_layerCake (F : PlaneLp 2) {p : ℝ} (hp : 1 < p) :
    (∫⁻ z, ENNReal.ofReal ((‖beurlingL2 F z‖/2)^p/p)) =
      ∫⁻ t in Ioi 0, (volume : Measure ℂ) {z | t ≤ ‖beurlingL2 F z‖/2} *
        ENNReal.ofReal (t^(p-1)) := by
  have h := lintegral_comp_eq_lintegral_meas_le_mul (volume : Measure ℂ)
    (f := fun z => ‖beurlingL2 F z‖/2) (g := fun t => t^(p-1))
    (Eventually.of_forall fun _ => by positivity)
    (((Lp.stronglyMeasurable (beurlingL2 F)).measurable.norm.div_const 2).aemeasurable)
    (fun _ _ => intervalIntegral.intervalIntegrable_rpow' (by linarith))
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg ht.le _)
  have e (z : ℂ) : (∫ t in 0..‖beurlingL2 F z‖/2, t^(p-1)) =
      (‖beurlingL2 F z‖/2)^p/p := by
    rw [integral_rpow (Or.inl (by linarith)),show p-1+1=p by ring,
      Real.zero_rpow (by linarith : p ≠ 0),sub_zero]
  simp_rw [e] at h
  exact h

theorem weighted_truncation_bound (F : PlaneLp 2) {p t : ℝ} (_hp : 1 < p) (ht : 0 < t) :
    (volume : Measure ℂ) {z | t ≤ ‖beurlingL2 F z‖/2} * ENNReal.ofReal (t^(p-1)) ≤
      (∫⁻ z in (highSet F t)ᶜ, ENNReal.ofReal (‖F z‖^2)) * ENNReal.ofReal (t^(p-3)) +
      ENNReal.ofReal weakTypeConstant *
        ((∫⁻ z in highSet F t, ENNReal.ofReal ‖F z‖) * ENNReal.ofReal (t^(p-2))) := by
  have es : {z | t ≤ ‖beurlingL2 F z‖/2} = {z | ENNReal.ofReal t+ENNReal.ofReal t ≤ ‖beurlingL2 F z‖ₑ} := by
    ext z
    simp only [mem_ofPred_eq,← ENNReal.ofReal_add ht.le ht.le,← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
    constructor <;> intro h <;> linarith
  rw [es]
  have h := beurling_truncation_bound F ht
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp F).aestronglyMeasurable).mp (Lp.memLp F)
  rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)] at h
  simp_rw [← ofReal_norm] at h
  have r1 : ENNReal.ofReal (t^(p-1)) / (ENNReal.ofReal t)^2 = ENNReal.ofReal (t^(p-3)) := by
    rw [← ENNReal.ofReal_pow ht.le,← ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht),
      ← Real.rpow_natCast t 2,← Real.rpow_sub ht]
    norm_num
    ring_nf
  have r2 : ENNReal.ofReal (t^(p-1)) / ENNReal.ofReal t = ENNReal.ofReal (t^(p-2)) := by
    rw [← ENNReal.ofReal_div_of_pos ht]
    congr 1
    calc
      _ = t^(p-1)/t^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub ht,show p-1-1=p-2 by ring]
  calc
    _ ≤ (((∫⁻ z in (highSet F t)ᶜ, ENNReal.ofReal (‖F z‖^2)) / (ENNReal.ofReal t)^2) +
        (ENNReal.ofReal weakTypeConstant * (∫⁻ z in highSet F t, ENNReal.ofReal ‖F z‖))/ENNReal.ofReal t) *
          ENNReal.ofReal (t^(p-1)) := by
      exact mul_le_mul_left (by simpa only [ofReal_norm] using h) _
    _ = _ := by
      rw [add_mul,div_eq_mul_inv,div_eq_mul_inv]
      have rr1 : ((ENNReal.ofReal t)^2)⁻¹ * ENNReal.ofReal (t^(p-1)) =
          ENNReal.ofReal (t^(p-3)) := by
        rw [mul_comm,← div_eq_mul_inv,r1]
      have rr2 : (ENNReal.ofReal t)⁻¹ * ENNReal.ofReal (t^(p-1)) =
          ENNReal.ofReal (t^(p-2)) := by rw [mul_comm,← div_eq_mul_inv,r2]
      rw [mul_assoc _ ((ENNReal.ofReal t)^2)⁻¹ _,rr1,mul_assoc _ (ENNReal.ofReal t)⁻¹ _,rr2,mul_assoc]

theorem beurling_scaled_moment_bound (F : PlaneLp 2) {p : ℝ} (hp : 1 < p) (hp' : p < 2) :
    (∫⁻ z, ENNReal.ofReal ((‖beurlingL2 F z‖/2)^p/p)) ≤
      (∫⁻ z, ENNReal.ofReal (‖F z‖^p/(2-p))) +
        ENNReal.ofReal weakTypeConstant * ∫⁻ z, ENNReal.ofReal (‖F z‖^p/(p-1)) := by
  let lo (t : ℝ) := (∫⁻ z in (highSet F t)ᶜ, ENNReal.ofReal (‖F z‖^2)) * ENNReal.ofReal (t^(p-3))
  let hi (t : ℝ) := (∫⁻ z in highSet F t, ENNReal.ofReal ‖F z‖) * ENNReal.ofReal (t^(p-2))
  have lm : Measurable lo := by
    let s : Set (ℝ × ℂ) := {x | ‖F x.2‖ < x.1}
    have e (t : ℝ) : {z | (t,z) ∈ s} = (highSet F t)ᶜ := by
      ext z; simp [s,highSet,not_le]
    have hh := tail_weight_measurable s
      (measurableSet_lt ((Lp.stronglyMeasurable F).measurable.norm.comp measurable_snd) measurable_fst)
      (fun z => ENNReal.ofReal (‖F z‖^2)) (fun t => ENNReal.ofReal (t^(p-3)))
      ((Lp.stronglyMeasurable F).measurable.norm.pow_const 2).ennreal_ofReal (by fun_prop)
    simpa only [e] using hh
  have hm : Measurable hi := by
    let s : Set (ℝ × ℂ) := {x | x.1 ≤ ‖F x.2‖}
    have hh := tail_weight_measurable s
      (measurableSet_le measurable_fst ((Lp.stronglyMeasurable F).measurable.norm.comp measurable_snd))
      (fun z => ENNReal.ofReal ‖F z‖) (fun t => ENNReal.ofReal (t^(p-2)))
      (Lp.stronglyMeasurable F).measurable.norm.ennreal_ofReal (by fun_prop)
    exact hh
  rw [beurling_layerCake F hp]
  calc
    _ ≤ ∫⁻ t in Ioi 0, lo t + ENNReal.ofReal weakTypeConstant * hi t :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        weighted_truncation_bound F hp ht)
    _ = (∫⁻ t in Ioi 0, lo t) + ENNReal.ofReal weakTypeConstant * ∫⁻ t in Ioi 0, hi t := by
      rw [lintegral_add_left lm,lintegral_const_mul _ hm]
    _ = _ := by
      rw [show (∫⁻ t in Ioi 0, lo t) = _ from low_tail_integral F hp hp',
        show (∫⁻ t in Ioi 0, hi t) = _ from high_tail_integral F hp hp']

def marcinkiewiczConstant (p : ℝ) : ℝ :=
  (p*2^p)*(1/(2-p) + weakTypeConstant/(p-1))

theorem marcinkiewiczConstant_nonneg {p : ℝ} (hp : 1 < p) (hp' : p < 2) :
    0 ≤ marcinkiewiczConstant p := by
  unfold marcinkiewiczConstant
  have a : 0 < 2-p := by linarith
  have b : 0 < p-1 := by linarith
  positivity [weakTypeConstant_nonneg]

/-- Strong-type estimate on the intersection of the L² and Lᵖ
domains, 1 < p < 2, expressed directly by the p-th moments. -/
theorem beurling_moment_bound (F : PlaneLp 2) {p : ℝ} (hp : 1 < p) (hp' : p < 2) :
    (∫⁻ z, ‖beurlingL2 F z‖ₑ^p) ≤
      ENNReal.ofReal (marcinkiewiczConstant p) * ∫⁻ z, ‖F z‖ₑ^p := by
  let A := p*2^p
  have pp : 0 < p := by linarith
  have Ann : 0 ≤ A := by dsimp [A]; positivity
  have qpos : 0 < 2-p := by linarith
  have spos : 0 < p-1 := by linarith
  have h := beurling_scaled_moment_bound F hp hp'
  have mulh := mul_le_mul_right h (ENNReal.ofReal A)
  have mleft : Measurable (fun z : ℂ => ENNReal.ofReal ((‖beurlingL2 F z‖/2)^p/p)) := by fun_prop
  have mf : Measurable (fun z : ℂ => ENNReal.ofReal (‖F z‖^p)) := by fun_prop
  have leq : (ENNReal.ofReal A * ∫⁻ z, ENNReal.ofReal ((‖beurlingL2 F z‖/2)^p/p)) =
      ∫⁻ z, ‖beurlingL2 F z‖ₑ^p := by
    rw [← lintegral_const_mul _ mleft]
    apply lintegral_congr
    intro z
    rw [← ENNReal.ofReal_mul Ann,← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) pp.le]
    congr 1
    dsimp [A]
    rw [Real.div_rpow (norm_nonneg _) (by norm_num : 0 ≤ (2:ℝ))]
    field_simp [pp.ne', (Real.rpow_pos_of_pos (by norm_num : 0 < (2:ℝ)) p).ne']
  have right (q : ℝ) (hq : 0 < q) :
      (∫⁻ z, ENNReal.ofReal (‖F z‖^p/q)) = ENNReal.ofReal (1/q) * ∫⁻ z, ‖F z‖ₑ^p := by
    have eq (z : ℂ) : ENNReal.ofReal (‖F z‖^p/q) =
        ENNReal.ofReal (1/q)*ENNReal.ofReal (‖F z‖^p) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/q)]
      congr 1
      ring
    simp_rw [eq]
    rw [lintegral_const_mul _ mf]
    simp_rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) pp.le]
  calc
    _ = _ := leq.symm
    _ ≤ ENNReal.ofReal A * ((∫⁻ z, ENNReal.ofReal (‖F z‖^p/(2-p))) +
      ENNReal.ofReal weakTypeConstant * ∫⁻ z, ENNReal.ofReal (‖F z‖^p/(p-1))) := mulh
    _ = _ := by
      rw [right _ qpos,right _ spos,← mul_assoc (ENNReal.ofReal weakTypeConstant),← add_mul,
        ← mul_assoc,← ENNReal.ofReal_mul weakTypeConstant_nonneg,
        ← ENNReal.ofReal_add (by positivity : 0 ≤ 1/(2-p)) (by positivity [weakTypeConstant_nonneg] :
          0 ≤ weakTypeConstant*(1/(p-1))),← ENNReal.ofReal_mul Ann]
      congr 2
      unfold marcinkiewiczConstant A
      ring

theorem beurling_memLp_below_two (F : PlaneLp 2) {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hf : MemLp F (ENNReal.ofReal p) volume) :
    MemLp (beurlingL2 F) (ENNReal.ofReal p) volume := by
  have pp : 0 < p := by linarith
  have h0 := ENNReal.ofReal_ne_zero_iff.mpr pp
  have h1 : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have ffinite := (memLp_iff_lintegral_rpow_eNorm_lt_top h0 h1 hf.aestronglyMeasurable).mp hf
  rw [ENNReal.toReal_ofReal pp.le] at ffinite
  apply (memLp_iff_lintegral_rpow_eNorm_lt_top h0 h1
    (Lp.stronglyMeasurable (beurlingL2 F)).aestronglyMeasurable).mpr
  rw [ENNReal.toReal_ofReal pp.le]
  exact (beurling_moment_bound F hp hp').trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ffinite)

theorem beurling_eLpNorm_below_two (F : PlaneLp 2) {p : ℝ} (hp : 1 < p) (hp' : p < 2) :
    eLpNorm (beurlingL2 F) (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (marcinkiewiczConstant p))^(1/p) * eLpNorm F (ENNReal.ofReal p) volume := by
  have pp : 0 < p := by linarith
  have h0 := ENNReal.ofReal_ne_zero_iff.mpr pp
  have h1 : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 h1
    (Lp.stronglyMeasurable (beurlingL2 F)).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 h1 (Lp.stronglyMeasurable F).aestronglyMeasurable,
    ENNReal.toReal_ofReal pp.le,← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/p)]
  exact ENNReal.rpow_le_rpow (beurling_moment_bound F hp hp') (by positivity)

end Quasiconformal.AhlforsBers
end
