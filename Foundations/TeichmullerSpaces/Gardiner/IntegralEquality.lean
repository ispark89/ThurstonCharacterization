/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.QuadraticNorm

@[expose] public section
/-! # Equality in the Beltrami--quadratic integral bound

The measure is arbitrary, so the result can be applied to each
measurable coordinate piece of a compact surface. Nonvanishing of the
quadratic coefficient is only needed to identify the phase there. -/
open MeasureTheory Filter
noncomputable section
namespace Teichmuller.Gardiner
open Surface.SphereQuadratic
variable {α : Type*} [MeasurableSpace α] {m : Measure α}

theorem integral_phase_equality {μ q : α → ℂ} {k : ℝ}
    (hq : Integrable (fun z => ‖q z‖) m)
    (hi : Integrable (fun z => (μ z * q z).re) m)
    (bound : ∀ᵐ z ∂m, ‖μ z‖ ≤ k)
    (eq : (∫ z, (μ z * q z).re ∂m) = k * ∫ z, ‖q z‖ ∂m) :
    ∀ᵐ z ∂m, q z ≠ 0 → μ z = (k:ℂ) * phase (q z) := by
  let d (z : α) := k * ‖q z‖ - (μ z * q z).re
  have int : Integrable d m := (hq.const_mul k).sub hi
  have nn : 0 ≤ᵐ[m] d := by
    filter_upwards [bound] with z hz
    dsimp [d]
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (by rw [norm_mul]; gcongr))
  have dz : ∫ z, d z ∂m = 0 := by
    rw [show (∫ z, d z ∂m) =
        (∫ z, k * ‖q z‖ ∂m) - ∫ z, (μ z * q z).re ∂m from
      integral_sub (hq.const_mul k) hi,integral_const_mul,eq,sub_self]
  have ez := (integral_eq_zero_iff_of_nonneg_ae nn int).mp dz
  filter_upwards [ez,bound] with z e₀ b nz
  have eqre : (μ z * q z).re = k * ‖q z‖ := by dsimp [d] at e₀; linarith
  have nb : ‖μ z * q z‖ ≤ k * ‖q z‖ := by rw [norm_mul]; gcongr
  have hreal : (μ z * q z).im = 0 := by
    have s := pow_le_pow_left₀ (norm_nonneg _) nb 2
    rw [Complex.sq_norm,Complex.normSq_apply,eqre] at s
    nlinarith
  have eqc : μ z * q z = (k:ℂ) * (‖q z‖:ℂ) := by
    apply Complex.ext
    · simpa using eqre
    · simpa using hreal
  apply mul_right_cancel₀ nz
  rw [eqc,mul_assoc,phase_mul]

end Teichmuller.Gardiner
end
