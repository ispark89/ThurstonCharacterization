/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Cylinders.StripArea

@[expose] public section
open Surface Surface.FiniteType
/-! # Directional energy of a strip map

The pointwise Beltrami bound controls the squared norm of each unit
directional derivative by the absolute Jacobian times (1+k)/(1-k).
Integration over a subset of a period cell uses only the strip area
estimate and almost everywhere differentiability. -/
open MeasureTheory Set Complex Filter
open scoped ComplexConjugate
noncomputable section
namespace RiemannSurface.Cylinders
open Surface.Beltrami

private theorem linear_expansion (T : ℂ →L[ℝ] ℂ) (u : ℂ) :
    T u = dz T * u + dbar T * conj u := by
  have e : u = u.re • (1 : ℂ) + u.im • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    T u = T (u.re • (1 : ℂ) + u.im • I) := congrArg T e
    _ = _ := by
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
      apply Complex.ext <;> simp [dz,dbar] <;> ring

private theorem directional_point {k : ℝ} (kn : 0 ≤ k) (kl : k < 1)
    (T : ℂ →L[ℝ] ℂ) (bd : ‖dbar T‖ ≤ k * ‖dz T‖) (a : ℂ) (ha : ‖a‖ = 1) :
    ‖T a‖^2 ≤ ((1+k)/(1-k)) * |Weyl.jac T| := by
  have est : ‖T a‖ ≤ ‖dz T‖ + ‖dbar T‖ := by
    rw [linear_expansion]
    simpa only [norm_mul,Complex.norm_conj,ha,mul_one] using norm_add_le (dz T * a) (dbar T * conj a)
  have pos : 0 < 1-k := sub_pos.mpr kl
  refine (pow_le_pow_left₀ (norm_nonneg _) est 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self (Weyl.jac T)) (by positivity))
  rw [Weyl.jac_eq, div_mul_eq_mul_div, le_div_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_right bd (add_nonneg (norm_nonneg (dz T)) (norm_nonneg (dbar T)))]

theorem directional_upper {H L k : ℝ} {f : ℂ → ℂ}
    (hp : 0 < H) (lp : 0 < L) (c : ContinuousOn f (strip H))
    (b : BijOn f (strip H) (strip L))
    (step : ∀ z ∈ strip H, f (z + 1) = f z + 1)
    (diff : ∀ᵐ z : ℂ, z ∈ strip H → DifferentiableAt ℝ f z)
    (kn : 0 ≤ k) (kl : k < 1)
    (bd : ∀ᵐ z : ℂ, z ∈ strip H →
      ‖dbar (fderiv ℝ f z)‖ ≤ k * ‖dz (fderiv ℝ f z)‖)
    {s : Set ℂ} (inc : s ⊆ unitRect H) (a : ℂ) (ha : ‖a‖ = 1) :
    (∫ z in s, ‖fderiv ℝ f z a‖^2) ≤ ((1+k)/(1-k))*L := by
  obtain ⟨int,area⟩ := strip_area hp lp c b step diff
  let K := (1+k)/(1-k)
  let g (z : ℂ) := K * |Weyl.jac (fderiv ℝ f z)|
  have kp : 0 ≤ K := div_nonneg (by positivity) (sub_nonneg.mpr kl.le)
  have gi : IntegrableOn g (unitRect H) := int.const_mul K
  have ge : 0 ≤ᵐ[volume.restrict (unitRect H)] g :=
    Eventually.of_forall fun _ => mul_nonneg kp (abs_nonneg _)
  have op : IsOpen (strip H) := isOpen_lt Complex.continuous_im.abs continuous_const
  have le : (fun z => ‖fderiv ℝ f z a‖^2) ≤ᵐ[volume.restrict s] g := by
    apply ae_restrict_of_ae_restrict_of_subset (show s ⊆ strip H from fun _ hz => (inc hz).1)
    filter_upwards [ae_restrict_of_ae bd,ae_restrict_mem op.measurableSet] with z hz hi
    exact directional_point kn kl _ (hz hi) a ha
  have m : Measurable (fun z => ‖fderiv ℝ f z a‖^2) :=
    (((show Continuous (fun T : ℂ →L[ℝ] ℂ => T a) by fun_prop).measurable.comp
      (measurable_fderiv ℝ f)).norm).pow_const 2
  have di : IntegrableOn (fun z => ‖fderiv ℝ f z a‖^2) s := by
    apply (gi.mono_set inc).mono' m.aestronglyMeasurable
    filter_upwards [le] with z hz
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ ∫ z in s, g z := integral_mono_ae di (gi.mono_set inc) le
    _ ≤ ∫ z in unitRect H, g z := setIntegral_mono_set gi ge (Eventually.of_forall fun _ h => inc h)
    _ ≤ K * L := by
      unfold g
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left area kp

end RiemannSurface.Cylinders
end
