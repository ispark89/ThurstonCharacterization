/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.RegularizedPairing
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.PeakFunction

@[expose] public section
/-! # Mass and limit of the regularized Cauchy kernel -/
open MeasureTheory Filter Set Topology Complex SchwartzMap Metric
open scoped ENNReal FourierTransform ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers

private theorem radial_primitive {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (fun x : ℝ => -ε / (2*(ε+x^2))) (t*(ε/(ε+t^2)^2)) t := by
  have hd : 2*(ε+t^2) ≠ 0 := by positivity
  convert (hasDerivAt_const t (-ε)).div
    (((hasDerivAt_id t).pow 2).const_add ε |>.const_mul 2) hd using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp
    ring

theorem massReg_radial_integral {ε : ℝ} (hε : 0 < ε) :
    (∫ t in Ioi (0:ℝ), t*(ε/(ε+t^2)^2)) = 1/2 := by
  have hlim : Tendsto (fun t : ℝ => -ε / (2*(ε+t^2))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact (tendsto_atTop_add_const_left atTop ε (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul_atTop (by norm_num)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => radial_primitive hε t)
    (fun t ht => by have : 0 < t := ht; positivity) hlim]
  field_simp
  ring

/-- Exact π mass, with the normalization of Lebesgue measure used by
the concrete Fourier multiplier. -/
theorem massReg_integral {ε : ℝ} (hε : 0 < ε) : (∫ z : ℂ, massReg ε z) = Real.pi := by
  unfold massReg regDen
  rw [integral_fun_norm_addHaar volume (fun t => ε/(ε+t^2)^2)]
  simp only [Complex.finrank_real_complex, Nat.reduceSub,pow_one,smul_eq_mul]
  rw [massReg_radial_integral hε]
  simp [Measure.real]
  ring

theorem massReg_nonneg {ε : ℝ} (hε : 0 < ε) (z : ℂ) : 0 ≤ massReg ε z := by
  unfold massReg
  positivity

theorem massReg_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (massReg ε) := by
  by_contra hn
  have z := integral_undef hn
  rw [massReg_integral hε] at z
  exact Real.pi_ne_zero z

theorem massReg_scale {r : ℝ} (hr : 0 < r) (z : ℂ) :
    r^2 * massReg (r^2) (r • z) = massReg 1 z := by
  unfold massReg regDen
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h : 0 < 1+‖z‖^2 := by positivity
  field_simp

/-- The normalized smooth mass kernels form an approximate identity on
bounded continuous functions (continuity is needed only at the center). -/
theorem massReg_tendsto {g : ℂ → ℂ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ z, ‖g z‖ ≤ M) (w : ℂ) (hc : ContinuousAt g w) :
    Tendsto (fun r : ℝ => ∫ z : ℂ, (massReg (r^2) (z-w) : ℂ) * g z)
      (𝓝[>] 0) (𝓝 ((Real.pi:ℂ) * g w)) := by
  let F (r : ℝ) (z : ℂ) := (massReg 1 z : ℂ) * g (r • z + w)
  have lim : Tendsto (fun r => ∫ z, F r z) (𝓝[>] 0)
      (𝓝 (∫ z : ℂ, (massReg 1 z : ℂ) * g w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => M * massReg 1 z)
    · exact Eventually.of_forall fun r => by
        apply Measurable.aestronglyMeasurable
        unfold F massReg regDen
        fun_prop
    · exact Eventually.of_forall fun r => Eventually.of_forall fun z => by
        change ‖(massReg 1 z : ℂ) * g (r • z+w)‖ ≤ _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (massReg_nonneg one_pos z)]
        exact (mul_le_mul_of_nonneg_left (hb _) (massReg_nonneg one_pos z)).trans_eq (mul_comm _ _)
    · exact (massReg_integrable one_pos).const_mul M
    · exact Eventually.of_forall fun z => by
        have ht : Tendsto (fun r : ℝ => r • z + w) (𝓝[>] 0) (𝓝 w) := by
          have h : ContinuousAt (fun r : ℝ => r • z + w) 0 := by fun_prop
          simpa using h.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_const_nhds.mul (hc.tendsto.comp ht)
  rw [integral_mul_const,integral_complex_ofReal,massReg_integral one_pos] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  let H (z : ℂ) := (massReg (r^2) (z-w) : ℂ) * g z
  have ht := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z => H (z+w)) r (hR := hp.le)
  rw [Complex.finrank_real_complex, integral_add_right_eq_self] at ht
  have e : (fun z : ℂ => H (r • z+w)) = fun z => ((r^2)⁻¹ : ℝ) • F r z := by
    funext z
    have hs := massReg_scale hp z
    have hs' : massReg (r^2) (r • z) = (r^2)⁻¹ * massReg 1 z := by
      rw [← hs]
      field_simp
    change (massReg (r^2) (r • z+w-w) : ℂ) * g (r • z+w) = _
    rw [add_sub_cancel_right,hs']
    simp only [F,Complex.real_smul,Complex.ofReal_mul]
    ring
  rw [e, integral_smul] at ht
  rw [Complex.real_smul,Complex.real_smul] at ht
  exact mul_left_cancel₀ (by exact_mod_cast (by positivity : (r^2)⁻¹ ≠ 0)) ht

theorem beurlingReg_norm_le_kernel {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖beurlingReg ε z‖ ≤ ‖beurlingKernel z‖ := by
  by_cases hz : z = 0
  · simp [hz, beurlingReg,beurlingKernel]
  · rw [beurlingKernel_norm]
    exact (norm_beurlingReg_le hε z).trans
      ((inv_le_inv₀ (regDen_pos hε z) (sq_pos_of_pos (norm_pos_iff.mpr hz))).mpr (regDen_ge hε z).2)

theorem beurlingReg_zero_eq_kernel (z : ℂ) (hz : z ≠ 0) :
    beurlingReg 0 z = beurlingKernel z := by
  have h : z * conj z = (‖z‖^2 : ℝ) := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast at h
  unfold beurlingReg beurlingKernel regDen
  rw [zero_add,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_pow,← h]
  rw [mul_pow,mul_inv_rev]
  have hc : conj z ≠ 0 := by simpa using hz
  field_simp

theorem beurlingReg_tendsto (z : ℂ) (hz : z ≠ 0) :
    Tendsto (fun r : ℝ => beurlingReg (r^2) z) (𝓝[>] 0) (𝓝 (beurlingKernel z)) := by
  have h : ContinuousAt (fun r : ℝ => beurlingReg (r^2) z) 0 := by
    unfold beurlingReg regDen
    have h1 : ContinuousAt (fun r : ℝ => ((r^2 + ‖z‖^2)^2)⁻¹) 0 := by
      apply ContinuousAt.inv₀
      · fun_prop
      · simp [hz]
    exact h1.smul (continuousAt_const (y := (conj z)^2))
  simpa [beurlingReg_zero_eq_kernel z hz] using h.tendsto.mono_left nhdsWithin_le_nhds

theorem beurlingReg_ball_cancel (ε R : ℝ) :
    (∫ z in ball (0:ℂ) R, beurlingReg ε z) = 0 := by
  let s := ball (0:ℂ) R
  let a : Circle := ⟨I, mem_sphere_zero_iff_norm.mpr norm_I⟩
  let rot := rotation a
  have ea (z : ℂ) : rot z = I*z := rotation_apply a z
  have er (z : ℂ) : beurlingReg ε (rot z) = -beurlingReg ε z := by
    unfold beurlingReg regDen
    rw [rot.norm_map, ea, map_mul, Complex.conj_I, mul_pow, neg_pow, I_sq]
    norm_num
  have eq (z : ℂ) : s.indicator (beurlingReg ε) (rot z) = -s.indicator (beurlingReg ε) z := by
    have m : rot z ∈ s ↔ z ∈ s := by simp [s,rot.norm_map]
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz,indicator_of_mem (m.mpr hz),er]
    · rw [indicator_of_notMem hz,indicator_of_notMem (not_congr m |>.mpr hz),neg_zero]
  rw [← integral_indicator measurableSet_ball]
  change ∫ z, s.indicator (beurlingReg ε) z = 0
  have e := rot.measurePreserving.integral_comp rot.toHomeomorph.measurableEmbedding (s.indicator (beurlingReg ε))
  have e' : (∫ z, s.indicator (beurlingReg ε) z) = -(∫ z, s.indicator (beurlingReg ε) z) := by
    calc
      _ = ∫ z, s.indicator (beurlingReg ε) (rot z) := e.symm
      _ = ∫ z, -s.indicator (beurlingReg ε) z := integral_congr_ae (Eventually.of_forall eq)
      _ = _ := integral_neg _
  linear_combination (1/2:ℂ) * e'

/-- Smooth and hard truncation give the same principal-value integral on
the test class from v80. -/
theorem beurlingReg_integral_tendsto (f : ℂ → ℂ) (hf : Measurable f) (hi : Integrable f)
    {L : ℝ} (lip : ∀ z ∈ ball (0:ℂ) 1, ‖f z-f 0‖ ≤ L*‖z‖) :
    Tendsto (fun r : ℝ => ∫ z : ℂ, beurlingReg (r^2) z * f z)
      (𝓝[>] 0) (𝓝 (∫ z, regularizedKernel f z)) := by
  let h (z : ℂ) := f z - (ball (0:ℂ) 1).indicator (fun _ => f 0) z
  have hm : Measurable h := hf.sub (measurable_const.indicator measurableSet_ball)
  have it := regularizedKernel_integrable f hf hi lip
  have lim : Tendsto (fun r : ℝ => ∫ z : ℂ, beurlingReg (r^2) z * h z)
      (𝓝[>] 0) (𝓝 (∫ z, regularizedKernel f z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖regularizedKernel f z‖)
    · exact Eventually.of_forall fun r => by
        apply Measurable.aestronglyMeasurable
        have a : Measurable (beurlingReg (r^2)) := by unfold beurlingReg regDen; fun_prop
        exact a.mul hm
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hp : 0 < r := hr
      exact Eventually.of_forall fun z => by
        rw [norm_mul]
        change ‖beurlingReg (r^2) z‖ * ‖h z‖ ≤ ‖beurlingKernel z * h z‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (beurlingReg_norm_le_kernel (sq_pos_of_pos hp) z) (norm_nonneg _)
    · exact it.norm
    · filter_upwards [(volume : Measure ℂ).ae_ne (0:ℂ)] with z hz
      exact (beurlingReg_tendsto z hz).mul_const _
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  have i : Integrable (fun z : ℂ => beurlingReg (r^2) z * h z) := by
    apply it.norm.mono' ((by unfold beurlingReg regDen; fun_prop : Measurable (beurlingReg (r^2))).mul hm).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      change ‖beurlingReg (r^2) z * h z‖ ≤ ‖beurlingKernel z * h z‖
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (beurlingReg_norm_le_kernel (sq_pos_of_pos hp) z) (norm_nonneg _)
  have j : Integrable ((ball (0:ℂ) 1).indicator (fun z => beurlingReg (r^2) z * f 0)) := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    exact (((beurlingReg_memLp (sq_pos_of_pos hp)).locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall |>.mul_const _
  have e : (fun z : ℂ => beurlingReg (r^2) z * f z) =
      fun z => beurlingReg (r^2) z * h z + (ball (0:ℂ) 1).indicator (fun z => beurlingReg (r^2) z * f 0) z := by
    funext z
    by_cases hz : z ∈ ball (0:ℂ) 1 <;> simp [h,hz]; ring
  rw [e,integral_add i j,integral_indicator measurableSet_ball,integral_mul_const,beurlingReg_ball_cancel,zero_mul,add_zero]

/-- Principal-value identification on the dense set of Schwartz
∂̄-images. The representative of the multiplier is exactly ∂f. -/
theorem principalValue_beurling_schwartz (f : 𝓢(ℂ,ℂ)) (w : ℂ) :
    Tendsto (fun r : ℝ => ∫ z in (ball (0:ℂ) r)ᶜ,
      beurlingKernel z * schwartzDbar f (z+w))
      (𝓝[>] 0) (𝓝 (-(Real.pi:ℂ) * schwartzDz f w)) := by
  let g : ℂ → ℂ := fun z => schwartzDbar f (z+w)
  have gm : Measurable g := (schwartzDbar f).continuous.measurable.comp (measurable_id.add measurable_const)
  have gi : Integrable g := (schwartzDbar f).integrable.comp_add_right w
  let L := SchwartzMap.seminorm ℝ 0 1 (schwartzDbar f)
  have lip : ∀ z ∈ ball (0:ℂ) 1, ‖g z-g 0‖ ≤ L*‖z‖ := by
    intro z _
    simpa [g,L] using (schwartzDbar f).norm_sub_le_seminorm_mul_norm ℝ (x := w) (y := z+w)
  have smooth := beurlingReg_integral_tendsto g gm gi lip
  have mass := massReg_tendsto (schwartzDz f).continuous.measurable
    ((schwartzDz f).norm_le_seminorm ℝ) w (schwartzDz f).continuous.continuousAt
  have mass' := mass.neg
  have smooth' : Tendsto (fun r : ℝ => ∫ z : ℂ, beurlingReg (r^2) z * g z)
      (𝓝[>] 0) (𝓝 (-(Real.pi:ℂ) * schwartzDz f w)) := by
    rw [neg_mul]
    apply mass'.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp : 0 < r := hr
    rw [← regularized_schwartz_pair (sq_pos_of_pos hp) w f]
    change (∫ z : ℂ, beurlingReg (r^2) (z-w) * schwartzDbar f z) =
      ∫ z : ℂ, beurlingReg (r^2) z * g z
    rw [← integral_add_right_eq_self (fun z : ℂ => beurlingReg (r^2) (z-w) * schwartzDbar f z) w]
    simp only [add_sub_cancel_right,g]
  have v := tendsto_nhds_unique smooth smooth'
  have pv := principalValue_exists g gm gi lip
  rw [v] at pv
  exact pv

/-- The actual L² Fourier multiplier has the principal-value formula
almost everywhere on the dense image of Schwartz ∂̄. The coefficient
is the classical Beurling factor −1/π (written here without division). -/
theorem principalValue_beurlingL2_ae (f : 𝓢(ℂ,ℂ)) :
    ∀ᵐ w : ℂ,
      Tendsto (fun r : ℝ => ∫ z in (ball (0:ℂ) r)ᶜ,
        beurlingKernel z * schwartzDbar f (z+w))
        (𝓝[>] 0) (𝓝 (-(Real.pi:ℂ) * beurlingL2 (dbarLpLinear f) w)) := by
  rw [dbarLpLinear_apply,beurling_schwartz]
  filter_upwards [(schwartzDz f).coeFn_toLp (p := 2) (by norm_num) volume] with w hw
  rw [hw]
  exact principalValue_beurling_schwartz f w

end Quasiconformal.AhlforsBers
end
