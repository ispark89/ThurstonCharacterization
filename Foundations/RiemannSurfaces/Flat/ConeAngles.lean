/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.SingularChart
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section
/-! # Cone angle of the quadratic-differential normal form

The normal form constructed in SingularChart has coefficient
((m+2)/2)^2 z^m at a zero of order m. Compute the exact radial
length and circular arc length in this model. Their ratio scales
the ordinary coordinate angle by (m+2)/2, as in Strebel §14.1.
This is a calculation in the model, not a global triangulation theorem.
-/
open Complex Set MeasureTheory
noncomputable section
namespace RiemannSurface.Flat

def coneExponent (m : ℕ) : ℝ := (m : ℝ)/2+1

theorem coneExponent_pos (m : ℕ) : 0 < coneExponent m := by
  unfold coneExponent
  positivity

/-- The normalized model density is β |z|^(m/2). -/
theorem normal_form_density (m : ℕ) (z : ℂ) :
    Real.sqrt ‖((((m+2:ℕ):ℂ)/2)^2) * z^m‖ =
      coneExponent m * ‖z‖ ^ ((m:ℝ)/2) := by
  have h : (((m+2:ℕ):ℂ)/2) = (coneExponent m : ℂ) := by
    simp [coneExponent]
    ring
  rw [h,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (coneExponent_pos m),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (coneExponent_pos m).le, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
  ring_nf

/-- The real-parameter q-speed in the normalized model. -/
def coneModelSpeed (m : ℕ) (p : ℝ → ℂ) (t : ℝ) : ℝ :=
  coneExponent m * ‖p t‖ ^ ((m : ℝ)/2) * ‖deriv p t‖

theorem coneModelSpeed_eq (m : ℕ) (p : ℝ → ℂ) (t : ℝ) :
    coneModelSpeed m p t =
      Real.sqrt (‖((((m+2:ℕ):ℂ)/2)^2) * (p t)^m‖ * ‖deriv p t‖^2) := by
  rw [Real.sqrt_mul (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),
    normal_form_density]
  rfl

/-- A radial segment from the zero to coordinate radius r has length
r^β, where β=(m+2)/2. -/
theorem model_radial_length (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in 0..r, coneModelSpeed m (fun t : ℝ => (t : ℂ)) t) = r^coneExponent m := by
  have hm : (0:ℝ) ≤ (m:ℝ)/2 := by positivity
  have hh (t : ℝ) (ht : t ∈ uIcc (0:ℝ) r) :
      coneModelSpeed m (fun t : ℝ => (t : ℂ)) t = coneExponent m * t^((m:ℝ)/2) := by
    rw [uIcc_of_le hr] at ht
    unfold coneModelSpeed
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    have hder : deriv (fun t : ℝ => (t : ℂ)) t = 1 := ofRealCLM.hasDerivAt.deriv
    rw [hder,norm_one,mul_one]
  rw [intervalIntegral.integral_congr hh,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1:ℝ) < (m:ℝ)/2))]
  rw [Real.zero_rpow (by positivity : (m:ℝ)/2+1 ≠ 0),sub_zero]
  change coneExponent m * (r ^ coneExponent m / coneExponent m) = _
  field_simp [(coneExponent_pos m).ne']

/-- The circular arc of coordinate angle θ at coordinate radius r.
No assumption on θ beyond nonnegativity is required: the formula
also gives the total angle for a complete turn. -/
theorem model_circular_length (m : ℕ) {r θ : ℝ} (hr : 0 < r) :
    (∫ t in 0..θ, coneModelSpeed m (circleMap 0 r) t) =
      θ * coneExponent m * r^coneExponent m := by
  have h (t : ℝ) : coneModelSpeed m (circleMap 0 r) t =
      coneExponent m * r^coneExponent m := by
    unfold coneModelSpeed
    rw [norm_circleMap_zero,abs_of_pos hr,(hasDerivAt_circleMap 0 r t).deriv,
      norm_mul,norm_I,mul_one,norm_circleMap_zero,abs_of_pos hr,mul_assoc]
    congr 1
    calc
      r ^ ((m:ℝ)/2) * r = r ^ ((m:ℝ)/2) * r ^ (1:ℝ) := by rw [Real.rpow_one]
      _ = r ^ coneExponent m := by rw [← Real.rpow_add hr]; rfl
  simp_rw [h]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  ring

/-- The cone angle (arc-length/radial-length) is β times the ordinary
coordinate angle. In particular a complete circuit has angle
(m+2)π, at least 2π for every unmarked zero. -/
theorem model_angle_ratio (m : ℕ) {r θ : ℝ} (hr : 0 < r) :
    (∫ t in 0..θ, coneModelSpeed m (circleMap 0 r) t) /
      (∫ t in 0..r, coneModelSpeed m (fun t : ℝ => (t : ℂ)) t) =
        θ * coneExponent m := by
  rw [model_circular_length m hr, model_radial_length m hr.le,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr _).ne']

theorem model_full_angle_ge (m : ℕ) {r : ℝ} (hr : 0 < r) :
    2*Real.pi ≤
      (∫ t in 0..2*Real.pi, coneModelSpeed m (circleMap 0 r) t) /
      (∫ t in 0..r, coneModelSpeed m (fun t : ℝ => (t : ℂ)) t) := by
  rw [model_angle_ratio m hr]
  have h : (1:ℝ) ≤ coneExponent m := by
    unfold coneExponent
    have hn : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg _
    linarith
  simpa using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi)

end RiemannSurface.Flat
end
