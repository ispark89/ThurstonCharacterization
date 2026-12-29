/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.RegularizedCauchy
public import Foundations.Quasiconformal.AhlforsBers.BeurlingInterpolation

@[expose] public section
/-! # The regularized kernel and the concrete L² multiplier -/
open MeasureTheory Filter Set Topology Complex SchwartzMap ContinuousLinearMap Metric
open scoped ENNReal FourierTransform LineDeriv ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Beltrami

theorem regDen_ge {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ε ≤ regDen ε z ∧ ‖z‖^2 ≤ regDen ε z := by
  unfold regDen
  constructor <;> nlinarith [sq_nonneg ‖z‖]

theorem norm_cauchyReg_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖cauchyReg ε z‖ ≤ ε⁻¹ + 1 := by
  have hd := regDen_pos hε z
  have hh := regDen_ge hε z
  rw [cauchyReg,norm_smul,Complex.norm_conj,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),← div_eq_inv_mul]
  by_cases h : ‖z‖ ≤ 1
  · apply (div_le_div_of_nonneg_left (norm_nonneg _) hε hh.1).trans
    have a := (div_le_div_iff_of_pos_right hε).mpr h
    rw [one_div] at a
    linarith
  · have a : ‖z‖ ≤ regDen ε z := by nlinarith [hh.2, norm_nonneg z]
    have b := (div_le_one hd).mpr a
    linarith [inv_pos.mpr hε]

theorem norm_beurlingReg_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖beurlingReg ε z‖ ≤ (regDen ε z)⁻¹ := by
  have hd := regDen_pos hε z
  rw [beurlingReg,norm_smul,norm_pow,Complex.norm_conj,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd)),← div_eq_inv_mul]
  calc
    _ ≤ regDen ε z / (regDen ε z)^2 :=
      div_le_div_of_nonneg_right (regDen_ge hε z).2 (sq_nonneg _)
    _ = _ := by field_simp

theorem norm_massReg_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖(massReg ε z : ℂ)‖ ≤ (regDen ε z)⁻¹ := by
  have hd := regDen_pos hε z
  rw [Complex.norm_real, massReg, Real.norm_eq_abs, abs_of_pos (div_pos hε (sq_pos_of_pos hd))]
  calc
    _ ≤ regDen ε z / (regDen ε z)^2 :=
      div_le_div_of_nonneg_right (regDen_ge hε z).1 (sq_nonneg _)
    _ = _ := by field_simp

private theorem regDen_bound {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    (regDen ε z)⁻¹ ≤ ε⁻¹ :=
  inv_le_inv₀ (regDen_pos hε z) hε |>.mpr (regDen_ge hε z).1

private theorem memLp_of_regBound {ε : ℝ} (hε : 0 < ε) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g volume) (h : ∀ z, ‖g z‖ ≤ (regDen ε z)⁻¹) :
    MemLp g 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm hg).2
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0:ℂ) 2)]
  apply IntegrableOn.union
  · apply (integrableOn_const (C := (ε⁻¹)^2) (measure_ball_lt_top.ne)).mono'
      (hg.norm.pow 2).restrict
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((h z).trans (regDen_bound hε z)) 2
  · apply (Surface.SphereQuadratic.cubic_tail 2 (by norm_num)).mono' (hg.norm.pow 2).restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    have hr : 2 ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
    have hrp : 0 < ‖z‖ := by linarith
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ ((‖z‖^2)⁻¹)^2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (h z).trans ((inv_le_inv₀ (regDen_pos hε z) (sq_pos_of_pos hrp)).mpr (regDen_ge hε z).2)
      _ = (‖z‖^4)⁻¹ := by rw [← inv_pow, ← pow_mul]; norm_num
      _ ≤ (‖z‖^3)⁻¹ := by
        apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
        exact pow_le_pow_right₀ (by linarith) (by norm_num)

theorem beurlingReg_memLp {ε : ℝ} (hε : 0 < ε) :
    MemLp (beurlingReg ε) 2 volume := by
  apply memLp_of_regBound hε
  · apply Measurable.aestronglyMeasurable
    unfold beurlingReg regDen
    fun_prop
  · exact norm_beurlingReg_le hε

theorem massReg_memLp {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun z => (massReg ε z : ℂ)) 2 volume := by
  apply memLp_of_regBound hε
  · apply Measurable.aestronglyMeasurable
    unfold massReg regDen
    fun_prop
  · exact norm_massReg_le hε

theorem schwartzDz_dbar_comm (f : 𝓢(ℂ,ℂ)) :
    schwartzDz (schwartzDbar f) = schwartzDbar (schwartzDz f) := by
  apply (FourierTransform.fourierEquiv ℂ 𝓢(ℂ,ℂ)).injective
  ext z
  change (𝓕 (schwartzDz (schwartzDbar f))) z = (𝓕 (schwartzDbar (schwartzDz f))) z
  simp only [fourier_schwartzDz, fourier_schwartzDbar]
  ring

private theorem norm_cauchyReg_fderiv_le {ε : ℝ} (hε : 0 < ε) (z v : ℂ) :
    ‖fderiv ℝ (cauchyReg ε) z v‖ ≤ 3 * ε⁻¹ * ‖v‖ := by
  have hd := regDen_pos hε z
  have hinner : |inner ℝ z v| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm _ _
  rw [cauchyReg_fderiv hε]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Complex.norm_conj, Real.norm_eq_abs, abs_inv, abs_of_pos hd,
    abs_div, abs_pow, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h1 : (regDen ε z)⁻¹ * ‖v‖ ≤ ε⁻¹ * ‖v‖ :=
    mul_le_mul_of_nonneg_right (regDen_bound hε z) (norm_nonneg _)
  have h2 : 2 * |inner ℝ z v| / (regDen ε z)^2 * ‖z‖ ≤ 2 * ε⁻¹ * ‖v‖ := by
    calc
      _ ≤ 2 * (‖z‖ * ‖v‖) / (regDen ε z)^2 * ‖z‖ := by gcongr
      _ = 2 * ‖v‖ * (‖z‖^2 / (regDen ε z)^2) := by ring
      _ ≤ 2 * ‖v‖ * (regDen ε z / (regDen ε z)^2) := by
        gcongr
        exact (regDen_ge hε z).2
      _ = 2 * ‖v‖ * (regDen ε z)⁻¹ := by field_simp
      _ ≤ 2 * ‖v‖ * ε⁻¹ := by gcongr; exact (regDen_ge hε z).1
      _ = _ := by ring
  linarith

private theorem cauchyReg_line_parts {ε : ℝ} (hε : 0 < ε)
    (w v : ℂ) (f : 𝓢(ℂ,ℂ)) :
    (∫ z : ℂ, cauchyReg ε (z-w) * fderiv ℝ (f : ℂ → ℂ) z v) =
      -(∫ z : ℂ, fderiv ℝ (cauchyReg ε) (z-w) v * f z) := by
  let C : ℂ → ℂ := fun z => cauchyReg ε (z-w)
  have hc : Differentiable ℝ C := fun z =>
    (differentiableAt_comp_sub w).2 (cauchyReg_differentiable hε (z-w))
  have hd : ∀ z, fderiv ℝ C z = fderiv ℝ (cauchyReg ε) (z-w) :=
    fun z => fderiv_comp_sub w
  have m : AEStronglyMeasurable C volume := hc.continuous.aestronglyMeasurable
  have b : ∀ᵐ z : ℂ, ‖C z‖ ≤ ε⁻¹ + 1 :=
    Eventually.of_forall fun z => norm_cauchyReg_le hε (z-w)
  have mf : AEStronglyMeasurable (fun z => fderiv ℝ C z v) volume := by
    apply Measurable.aestronglyMeasurable
    simp_rw [hd,cauchyReg_fderiv hε]
    unfold regDen
    fun_prop
  have bf : ∀ᵐ z : ℂ, ‖fderiv ℝ C z v‖ ≤ 3 * ε⁻¹ * ‖v‖ :=
    Eventually.of_forall fun z => by rw [hd]; exact norm_cauchyReg_fderiv_le hε _ _
  have df : Integrable (fun z => fderiv ℝ (f : ℂ → ℂ) z v) := by
    simpa only [SchwartzMap.lineDerivOp_apply, f.differentiable.differentiableAt.lineDeriv_eq_fderiv]
      using (∂_{v} f).integrable
  have i := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f.integrable.bdd_mul mf bf) (df.bdd_mul m b) (f.integrable.bdd_mul m b)
    (fun x _ => hc x) (fun x _ => f.differentiable x)
  simpa only [hd,C] using i

private theorem integral_reg_combo {ε : ℝ} (hε : 0 < ε)
    (w a : ℂ) (f : 𝓢(ℂ,ℂ)) :
    (∫ z : ℂ, cauchyReg ε (z-w) *
       ((fderiv ℝ (f : ℂ → ℂ) z 1 + a * fderiv ℝ (f : ℂ → ℂ) z I)/2)) =
      -(∫ z : ℂ, ((fderiv ℝ (cauchyReg ε) (z-w) 1 +
        a * fderiv ℝ (cauchyReg ε) (z-w) I)/2) * f z) := by
  have l (v : ℂ) : Integrable (fun z : ℂ => cauchyReg ε (z-w) * fderiv ℝ (f : ℂ → ℂ) z v) := by
    have df : Integrable (fun z => fderiv ℝ (f : ℂ → ℂ) z v) := by
      simpa only [SchwartzMap.lineDerivOp_apply,f.differentiable.differentiableAt.lineDeriv_eq_fderiv]
        using (∂_{v} f).integrable
    exact df.bdd_mul ((cauchyReg_differentiable hε).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z => norm_cauchyReg_le hε (z-w))
  have r (v : ℂ) : Integrable (fun z : ℂ => fderiv ℝ (cauchyReg ε) (z-w) v * f z) := by
    apply f.integrable.bdd_mul (c := 3*ε⁻¹*‖v‖) _ (Eventually.of_forall fun z => norm_cauchyReg_fderiv_le hε (z-w) v)
    apply Measurable.aestronglyMeasurable
    simp_rw [cauchyReg_fderiv hε]
    unfold regDen
    fun_prop
  calc
    _ = (∫ z : ℂ, (cauchyReg ε (z-w) * fderiv ℝ (f : ℂ → ℂ) z 1 +
      a * (cauchyReg ε (z-w) * fderiv ℝ (f : ℂ → ℂ) z I))/2) := by
      congr 1
      funext z
      ring
    _ = _ := by
      rw [integral_div,integral_add (l 1) ((l I).const_mul a),integral_const_mul,
        cauchyReg_line_parts hε w 1 f,cauchyReg_line_parts hε w I f]
      rw [show (fun z : ℂ => ((fderiv ℝ (cauchyReg ε) (z-w) 1 +
        a * fderiv ℝ (cauchyReg ε) (z-w) I)/2) * f z) =
        fun z => (fderiv ℝ (cauchyReg ε) (z-w) 1 * f z +
        a * (fderiv ℝ (cauchyReg ε) (z-w) I * f z))/2 from by funext z; ring]
      rw [integral_div,integral_add (r 1) ((r I).const_mul a),integral_const_mul]
      ring

/-- The integration-by-parts bridge, at an arbitrary translate, on Schwartz inputs. -/
theorem regularized_schwartz_pair {ε : ℝ} (hε : 0 < ε) (w : ℂ) (f : 𝓢(ℂ,ℂ)) :
    (∫ z : ℂ, beurlingReg ε (z-w) * schwartzDbar f z) =
      -(∫ z : ℂ, (massReg ε (z-w) : ℂ) * schwartzDz f z) := by
  have h1 := integral_reg_combo hε w (-I) (schwartzDbar f)
  have h2 := integral_reg_combo hε w I (schwartzDz f)
  simp only [neg_mul, ← sub_eq_add_neg] at h1
  change (∫ z : ℂ, cauchyReg ε (z-w) * dz (fderiv ℝ (⇑(schwartzDbar f)) z)) =
      -(∫ z : ℂ, dz (fderiv ℝ (cauchyReg ε) (z-w)) * schwartzDbar f z) at h1
  change (∫ z : ℂ, cauchyReg ε (z-w) * dbar (fderiv ℝ (⇑(schwartzDz f)) z)) =
      -(∫ z : ℂ, dbar (fderiv ℝ (cauchyReg ε) (z-w)) * schwartzDz f z) at h2
  simp only [cauchyReg_dz hε,neg_mul,integral_neg,neg_neg,← schwartzDz_apply] at h1
  simp only [cauchyReg_dbar hε,← schwartzDbar_apply] at h2
  rw [← h1, schwartzDz_dbar_comm]
  exact h2

theorem memLp_translate {g : ℂ → ℂ} (hg : MemLp g 2 volume) (w : ℂ) :
    MemLp (fun z => g (z-w)) 2 volume := by
  have i := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have m : AEStronglyMeasurable (fun z => g (z-w)) volume := by
    apply hg.aestronglyMeasurable.comp_quasiMeasurePreserving
    simpa [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℂ) (-w)).quasiMeasurePreserving
  exact (memLp_two_iff_integrable_sq_norm m).mpr (i.comp_sub_right w)

/-- The smooth regularization belongs to L² at every center. -/
def beurlingRegLp {ε : ℝ} (hε : 0 < ε) (w : ℂ) : PlaneLp 2 :=
  (memLp_translate (beurlingReg_memLp hε) w).toLp _

def massRegLp {ε : ℝ} (hε : 0 < ε) (w : ℂ) : PlaneLp 2 :=
  (memLp_translate (massReg_memLp hε) w).toLp _

theorem beurlingRegLp_ae {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    beurlingRegLp hε w =ᵐ[volume] fun z => beurlingReg ε (z-w) :=
  MemLp.coeFn_toLp _

theorem massRegLp_ae {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    massRegLp hε w =ᵐ[volume] fun z => (massReg ε (z-w) : ℂ) :=
  MemLp.coeFn_toLp _

theorem bilinearL2_integral (f g : PlaneLp 2) :
    bilinearL2 f g = ∫ z : ℂ, f z * g z := by
  rw [bilinearL2,lpPairing_eq_integral]
  rfl

/-- Actual, not postulated, pairing identity on all of L². The proof uses the
density of Schwartz ∂̄-images and the Fourier definition of the multiplier. -/
theorem regularized_beurling_pair {ε : ℝ} (hε : 0 < ε) (w : ℂ) (f : PlaneLp 2) :
    (∫ z : ℂ, beurlingReg ε (z-w) * f z) =
      -(∫ z : ℂ, (massReg ε (z-w) : ℂ) * beurlingL2 f z) := by
  let L : PlaneLp 2 →L[ℂ] ℂ := bilinearL2 (beurlingRegLp hε w)
  let R : PlaneLp 2 →L[ℂ] ℂ := -(bilinearL2 (massRegLp hε w)).comp beurlingL2
  have e : (L : PlaneLp 2 → ℂ) = R := by
    apply denseRange_dbarLpLinear.equalizer L.continuous R.continuous
    funext g
    change bilinearL2 (beurlingRegLp hε w) (dbarLpLinear g) =
      -bilinearL2 (massRegLp hε w) (beurlingL2 (dbarLpLinear g))
    rw [dbarLpLinear_apply,beurling_schwartz,bilinearL2_integral,bilinearL2_integral]
    have a : (∫ z : ℂ, beurlingRegLp hε w z * ((schwartzDbar g).toLp 2 volume) z) =
        ∫ z : ℂ, beurlingReg ε (z-w) * schwartzDbar g z := by
      apply integral_congr_ae
      filter_upwards [beurlingRegLp_ae hε w,(schwartzDbar g).coeFn_toLp (p := 2) (by norm_num) volume] with z hz hg
      rw [hz,hg]
    have b : (∫ z : ℂ, massRegLp hε w z * ((schwartzDz g).toLp 2 volume) z) =
        ∫ z : ℂ, (massReg ε (z-w) : ℂ) * schwartzDz g z := by
      apply integral_congr_ae
      filter_upwards [massRegLp_ae hε w,(schwartzDz g).coeFn_toLp (p := 2) (by norm_num) volume] with z hz hg
      rw [hz,hg]
    rw [a,b]
    exact regularized_schwartz_pair hε w g
  have eq := congr_fun e f
  change bilinearL2 (beurlingRegLp hε w) f = -bilinearL2 (massRegLp hε w) (beurlingL2 f) at eq
  rw [bilinearL2_integral,bilinearL2_integral] at eq
  convert eq using 1
  · apply integral_congr_ae
    filter_upwards [beurlingRegLp_ae hε w] with z hz
    rw [hz]
  · congr 1
    apply integral_congr_ae
    filter_upwards [massRegLp_ae hε w] with z hz
    rw [hz]

end Quasiconformal.AhlforsBers
end
