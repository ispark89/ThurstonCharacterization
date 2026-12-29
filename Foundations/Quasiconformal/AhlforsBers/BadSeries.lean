/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.OffSupport
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

@[expose] public section
/-! # Countable bad parts and the distribution estimate

The good/bad decomposition is not assumed to exist. These lemmas
perform the operator-theoretic estimate once a decomposition is given. -/
open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal BigOperators
noncomputable section
namespace Quasiconformal.AhlforsBers

def doubledDisks (c : ℕ → ℂ) (R : ℕ → ℝ) : Set ℂ :=
  ⋃ i, ball (c i) (2*R i)

theorem doubledDisks_measurable (c : ℕ → ℂ) (R : ℕ → ℝ) :
    MeasurableSet (doubledDisks c R) :=
  MeasurableSet.iUnion fun _i => measurableSet_ball

def atomL1 (c : ℂ) (R : ℝ) (b : PlaneLp 2) : ℝ :=
  ∫ z in ball c R, ‖b z‖

theorem atomL1_nonneg (c : ℂ) (R : ℝ) (b : PlaneLp 2) : 0 ≤ atomL1 c R b :=
  integral_nonneg fun _ => norm_nonneg _

/-- A nonpositive radius forces an atom with this support to be zero. -/
theorem beurlingL2_badAtom_bound_any_radius (c : ℂ) (R : ℝ) (f : PlaneLp 2)
    (supp : ∀ᵐ z : ℂ, z ∉ ball c R → f z = 0)
    (zeroMean : (∫ z in ball c R, f z) = 0) :
    IntegrableOn (beurlingL2 f) (ball c (2*R))ᶜ ∧
    (∫ w in (ball c (2*R))ᶜ, ‖beurlingL2 f w‖) ≤
      (kernelHormanderConstant / Real.pi) * ∫ z in ball c R, ‖f z‖ := by
  by_cases hp : 0 < R
  · exact beurlingL2_badAtom_bound c hp f supp zeroMean
  · have he : ball c R = ∅ := ball_eq_empty.mpr (le_of_not_gt hp)
    have hz : f = 0 := by
      apply Lp.ext
      filter_upwards [supp,Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℂ))] with z h hz
      rw [hz,Pi.zero_apply]
      exact h (by simp [he])
    subst f
    rw [map_zero]
    have h0 : (⇑(0 : PlaneLp 2)) =ᵐ[volume] (0 : ℂ → ℂ) := Lp.coeFn_zero ℂ 2 volume
    have hi : Integrable (⇑(0 : PlaneLp 2)) (volume : Measure ℂ) :=
      (integrable_zero ℂ ℂ volume).congr h0.symm
    refine ⟨hi.integrableOn,?_⟩
    simp only [he,Measure.restrict_empty,integral_zero_measure,mul_zero]
    rw [integral_congr_ae ((ae_restrict_of_ae h0).mono fun z hz => by rw [hz,Pi.zero_apply,norm_zero])]
    simp

/-- Off the union of doubled disks, the L¹ bound sums over a countable
bad part, provided its partial sums converge in L². In particular,
no summability of the individual L² norms is required. -/
theorem badSeries_lintegral_bound_allRadii (c : ℕ → ℂ) (R : ℕ → ℝ) (b : ℕ → PlaneLp 2)
    (supp : ∀ i, ∀ᵐ z : ℂ, z ∉ ball (c i) (R i) → b i z = 0)
    (zeroMean : ∀ i, (∫ z in ball (c i) (R i), b i z) = 0)
    (B : PlaneLp 2) (hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, b i) atTop (𝓝 B)) :
    (∫⁻ w in (doubledDisks c R)ᶜ, ‖beurlingL2 B w‖ₑ) ≤
      ENNReal.ofReal (kernelHormanderConstant / Real.pi) *
        ∑' i, ENNReal.ofReal (atomL1 (c i) (R i) (b i)) := by
  let μ := (volume : Measure ℂ).restrict (doubledDisks c R)ᶜ
  let F (i : ℕ) (w : ℂ) := ‖beurlingL2 (b i) w‖ₑ
  have a (i : ℕ) : (∫⁻ w, F i w ∂μ) ≤
      ENNReal.ofReal (kernelHormanderConstant / Real.pi) * ENNReal.ofReal (atomL1 (c i) (R i) (b i)) := by
    have inc : (doubledDisks c R)ᶜ ⊆ (ball (c i) (2*R i))ᶜ :=
      compl_subset_compl.mpr (subset_iUnion (fun j => ball (c j) (2*R j)) i)
    have bound := beurlingL2_badAtom_bound_any_radius (c i) (R i) (b i) (supp i) (zeroMean i)
    calc
      _ ≤ ∫⁻ w in (ball (c i) (2*R i))ᶜ, F i w := lintegral_mono_set inc
      _ = ENNReal.ofReal (∫ w in (ball (c i) (2*R i))ᶜ, ‖beurlingL2 (b i) w‖) :=
        (ofReal_integral_norm_eq_lintegral_eNorm bound.1).symm
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (div_nonneg kernelHormanderConstant_nonneg Real.pi_pos.le)]
        exact ENNReal.ofReal_le_ofReal bound.2
  have l : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, beurlingL2 (b i)) atTop (𝓝 (beurlingL2 B)) := by
    simpa only [Function.comp_def,map_sum] using (beurlingL2.continuous.tendsto B).comp hsum
  obtain ⟨u,hu,hl⟩ := (tendstoInMeasure_of_tendsto_Lp l).exists_seq_tendsto_ae
  have eqs : ∀ᵐ w : ℂ, ∀ n : ℕ,
      (∑ i ∈ Finset.range n, beurlingL2 (b i)) w = ∑ i ∈ Finset.range n, beurlingL2 (b i) w := by
    apply ae_all_iff.mpr
    intro n
    exact (Lp.coeFn_finsetSum (Finset.range n) (fun i => beurlingL2 (b i))).mono fun w hw => by
      rw [hw,Finset.sum_apply]
  have normLe : ∀ᵐ w ∂μ, ‖beurlingL2 B w‖ₑ ≤ ∑' i, F i w := by
    filter_upwards [ae_restrict_of_ae hl,ae_restrict_of_ae eqs] with w hw he
    apply le_of_tendsto' hw.eNorm
    intro n
    rw [he (u n)]
    exact (eNorm_sum_le _ _).trans (sum_le_tsum _)
  calc
    _ ≤ ∫⁻ w, ∑' i, F i w ∂μ := lintegral_mono_ae normLe
    _ = ∑' i, ∫⁻ w, F i w ∂μ := lintegral_tsum (fun i =>
      (Lp.stronglyMeasurable (beurlingL2 (b i))).measurable.eNorm.aemeasurable)
    _ ≤ ∑' i, ENNReal.ofReal (kernelHormanderConstant / Real.pi) * ENNReal.ofReal (atomL1 (c i) (R i) (b i)) :=
      tsum_le_tsum a
    _ = _ := ENNReal.tsum_mul_left

/-- A finite total atom L¹ mass yields actual integrability of the
bad-part operator output outside the exceptional disks. -/
theorem badSeries_integrableOff_allRadii (c : ℕ → ℂ) (R : ℕ → ℝ) (b : ℕ → PlaneLp 2)
    (supp : ∀ i, ∀ᵐ z : ℂ, z ∉ ball (c i) (R i) → b i z = 0)
    (zeroMean : ∀ i, (∫ z in ball (c i) (R i), b i z) = 0)
    (B : PlaneLp 2) (hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, b i) atTop (𝓝 B))
    (finiteMass : (∑' i, ENNReal.ofReal (atomL1 (c i) (R i) (b i))) ≠ ∞) :
    IntegrableOn (beurlingL2 B) (doubledDisks c R)ᶜ := by
  refine ⟨(Lp.stronglyMeasurable (beurlingL2 B)).aestronglyMeasurable,?_⟩
  exact (badSeries_lintegral_bound_allRadii c R b supp zeroMean B hsum).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top finiteMass.lt_top)

/-- Chebyshev for the good part, with constant one from the actual
L² isometry. -/
theorem beurling_good_level_bound (g : PlaneLp 2) {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞) :
    (volume : Measure ℂ) {w | t ≤ ‖beurlingL2 g w‖ₑ} ≤ ENNReal.ofReal (‖g‖^2) / t^2 := by
  have h := mul_meas_ge_le_pow_eLpNorm' (volume : Measure ℂ)
    (p := 2) (f := ⇑(beurlingL2 g)) (by norm_num) (by norm_num) t
  have e : eLpNorm (⇑(beurlingL2 g)) 2 volume = ENNReal.ofReal ‖g‖ := by
    rw [← beurlingL2_norm g,Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp (beurlingL2 g)).eLpNorm_ne_top]
  rw [e] at h
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_two] at h
  rw [← ENNReal.ofReal_pow (norm_nonneg _)] at h
  apply (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ ht)) (Or.inl (by finiteness))).mpr
  simpa only [mul_comm] using h

/-- A CZ decomposition, once provided, gives the distribution estimate
for the concrete L² operator. The exceptional region, good-part
energy, and total atom L¹ mass appear explicitly; existence of such
a decomposition is a separate mathematical step. -/
theorem beurling_decomposition_level_bound_allRadii
    (c : ℕ → ℂ) (R : ℕ → ℝ) (b : ℕ → PlaneLp 2)
    (supp : ∀ i, ∀ᵐ z : ℂ, z ∉ ball (c i) (R i) → b i z = 0)
    (zeroMean : ∀ i, (∫ z in ball (c i) (R i), b i z) = 0)
    (g B : PlaneLp 2) (hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, b i) atTop (𝓝 B))
    {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞) :
    (volume : Measure ℂ) {w | t+t ≤ ‖beurlingL2 (g+B) w‖ₑ} ≤
      volume (doubledDisks c R) + ENNReal.ofReal (‖g‖^2)/t^2 +
        (ENNReal.ofReal (kernelHormanderConstant / Real.pi) *
          ∑' i, ENNReal.ofReal (atomL1 (c i) (R i) (b i))) / t := by
  let U := doubledDisks c R
  let G := {w : ℂ | t ≤ ‖beurlingL2 g w‖ₑ}
  let D := {w : ℂ | t ≤ ‖beurlingL2 B w‖ₑ}
  have dm : MeasurableSet D := measurableSet_le measurable_const
    (Lp.stronglyMeasurable (beurlingL2 B)).measurable.eNorm
  have bad : (volume : Measure ℂ) (D ∩ Uᶜ) ≤
      (ENNReal.ofReal (kernelHormanderConstant / Real.pi) *
        ∑' i, ENNReal.ofReal (atomL1 (c i) (R i) (b i))) / t := by
    rw [← Measure.restrict_apply dm]
    refine (meas_ge_le_lintegral_div
      ((Lp.stronglyMeasurable (beurlingL2 B)).measurable.eNorm.aemeasurable) ht ht').trans ?_
    gcongr
    exact badSeries_lintegral_bound_allRadii c R b supp zeroMean B hsum
  have cover : ∀ᵐ w : ℂ, w ∈ {w | t+t ≤ ‖beurlingL2 (g+B) w‖ₑ} →
      w ∈ (U ∪ G) ∪ (D ∩ Uᶜ) := by
    have e := Lp.coeFn_add (beurlingL2 g) (beurlingL2 B)
    filter_upwards [e] with w hw hn
    change t+t ≤ ‖beurlingL2 (g+B) w‖ₑ at hn
    rw [map_add,hw] at hn
    change t+t ≤ ‖beurlingL2 g w + beurlingL2 B w‖ₑ at hn
    by_cases hu : w ∈ U
    · exact Or.inl (Or.inl hu)
    by_cases hg : w ∈ G
    · exact Or.inl (Or.inr hg)
    by_cases hb : w ∈ D
    · exact Or.inr ⟨hb,hu⟩
    have hg' : ‖beurlingL2 g w‖ₑ < t := lt_of_not_ge hg
    have hb' : ‖beurlingL2 B w‖ₑ < t := lt_of_not_ge hb
    exact False.elim ((not_lt_of_ge hn) ((eNorm_add_le _ _).trans_lt (ENNReal.add_lt_add hg' hb')))
  calc
    _ ≤ volume ((U ∪ G) ∪ (D ∩ Uᶜ)) := measure_mono_ae cover
    _ ≤ volume (U ∪ G) + volume (D ∩ Uᶜ) := measure_union_le _ _
    _ ≤ volume U + volume G + volume (D ∩ Uᶜ) := by gcongr; exact measure_union_le _ _
    _ ≤ _ := by gcongr; exact beurling_good_level_bound g ht ht'

theorem badSeries_lintegral_bound (c : ℕ → ℂ) (R : ℕ → ℝ) (b : ℕ → PlaneLp 2)
    (_hr : ∀ i, 0 < R i)
    (supp : ∀ i, ∀ᵐ z : ℂ, z ∉ ball (c i) (R i) → b i z = 0)
    (zeroMean : ∀ i, (∫ z in ball (c i) (R i), b i z) = 0)
    (B : PlaneLp 2) (hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, b i) atTop (𝓝 B)) :
    (∫⁻ w in (doubledDisks c R)ᶜ, ‖beurlingL2 B w‖ₑ) ≤
      ENNReal.ofReal (kernelHormanderConstant / Real.pi) *
        ∑' i, ENNReal.ofReal (atomL1 (c i) (R i) (b i)) :=
  badSeries_lintegral_bound_allRadii c R b supp zeroMean B hsum

theorem badSeries_integrableOff (c : ℕ → ℂ) (R : ℕ → ℝ) (b : ℕ → PlaneLp 2)
    (_hr : ∀ i, 0 < R i)
    (supp : ∀ i, ∀ᵐ z : ℂ, z ∉ ball (c i) (R i) → b i z = 0)
    (zeroMean : ∀ i, (∫ z in ball (c i) (R i), b i z) = 0)
    (B : PlaneLp 2) (hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, b i) atTop (𝓝 B))
    (finiteMass : (∑' i, ENNReal.ofReal (atomL1 (c i) (R i) (b i))) ≠ ∞) :
    IntegrableOn (beurlingL2 B) (doubledDisks c R)ᶜ :=
  badSeries_integrableOff_allRadii c R b supp zeroMean B hsum finiteMass

theorem beurling_decomposition_level_bound
    (c : ℕ → ℂ) (R : ℕ → ℝ) (b : ℕ → PlaneLp 2)
    (_hr : ∀ i, 0 < R i)
    (supp : ∀ i, ∀ᵐ z : ℂ, z ∉ ball (c i) (R i) → b i z = 0)
    (zeroMean : ∀ i, (∫ z in ball (c i) (R i), b i z) = 0)
    (g B : PlaneLp 2) (hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, b i) atTop (𝓝 B))
    {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞) :
    (volume : Measure ℂ) {w | t+t ≤ ‖beurlingL2 (g+B) w‖ₑ} ≤
      volume (doubledDisks c R) + ENNReal.ofReal (‖g‖^2)/t^2 +
        (ENNReal.ofReal (kernelHormanderConstant / Real.pi) *
          ∑' i, ENNReal.ofReal (atomL1 (c i) (R i) (b i))) / t :=
  beurling_decomposition_level_bound_allRadii c R b supp zeroMean g B hsum ht ht'

end Quasiconformal.AhlforsBers
end
