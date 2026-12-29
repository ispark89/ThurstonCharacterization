/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.PrincipalPotential
public import TeichmullerSpace.Automorphism

@[expose] public section
/-! # Principal Cauchy potentials at infinity. -/
open MeasureTheory Filter Set Topology Complex Metric Bornology
open Thurston.Sphere
open scoped ENNReal OnePoint Thurston.Sphere
noncomputable section
namespace Quasiconformal.AhlforsBers

theorem inv_sub_bound {R d : ℝ} (hd : 0 < d) {z w : ℂ}
    (hz : z ∈ ball (0:ℂ) R) (hw : R + d ≤ ‖w‖) :
    ‖(z-w)⁻¹‖ ≤ d⁻¹ := by
  have hz' : ‖z‖ < R := mem_ball_zero_iff.mp hz
  have h : d ≤ ‖z-w‖ := by linarith [norm_sub_norm_le w z, norm_sub_rev z w]
  rw [norm_inv]
  exact inv_le_inv₀ (by linarith) hd |>.mpr h

theorem cauchyPotential_far_bound {h : ℂ → ℂ} (hi : Integrable h) (R : ℝ)
    (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → h z = 0)
    {d : ℝ} (hd : 0 < d) (w : ℂ) (hw : R+d ≤ ‖w‖) :
    ‖cauchyPotential h w‖ ≤ (1/Real.pi) * (d⁻¹ * ∫ z : ℂ, ‖h z‖) := by
  rw [cauchyPotential,norm_mul,norm_neg,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
  filter_upwards [hs] with z hz
  by_cases h'z : z ∈ ball (0:ℂ) R
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (inv_sub_bound hd h'z hw) (norm_nonneg _)
  · simp [hz h'z]

theorem cauchyPotential_far_integrable {h : ℂ → ℂ} (hi : Integrable h) (R : ℝ)
    (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → h z = 0)
    {d : ℝ} (hd : 0 < d) (w : ℂ) (hw : R+d ≤ ‖w‖) :
    Integrable (fun z : ℂ => (z-w)⁻¹ * h z) := by
  apply (hi.norm.const_mul d⁻¹).mono'
  · exact (by fun_prop : Measurable (fun z : ℂ => (z-w)⁻¹)).aestronglyMeasurable.mul hi.aestronglyMeasurable
  · filter_upwards [hs] with z hz
    by_cases h'z : z ∈ ball (0:ℂ) R
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (inv_sub_bound hd h'z hw) (norm_nonneg _)
    · simp [hz h'z]

theorem cauchyPotential_far_lipschitz {h : ℂ → ℂ} (hi : Integrable h) (R : ℝ)
    (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → h z = 0)
    {d : ℝ} (hd : 0 < d) (w v : ℂ) (hw : R+d ≤ ‖w‖) (hv : R+d ≤ ‖v‖) :
    ‖cauchyPotential h w - cauchyPotential h v‖ ≤
      (1/Real.pi) * (d⁻¹*d⁻¹*‖w-v‖ * ∫ z : ℂ, ‖h z‖) := by
  rw [cauchyPotential,cauchyPotential,← mul_sub,← integral_sub
    (cauchyPotential_far_integrable hi R hs hd w hw) (cauchyPotential_far_integrable hi R hs hd v hv),
    norm_mul,norm_neg,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
  filter_upwards [hs] with z hz
  by_cases h'z : z ∈ ball (0:ℂ) R
  · have hn1 : z-w ≠ 0 := by
      intro h
      have e := sub_eq_zero.mp h
      have hz' := mem_ball_zero_iff.mp h'z
      rw [e] at hz'
      linarith
    have hn2 : z-v ≠ 0 := by
      intro h
      have e := sub_eq_zero.mp h
      have hz' := mem_ball_zero_iff.mp h'z
      rw [e] at hz'
      linarith
    have e : (z-w)⁻¹ * h z - (z-v)⁻¹ * h z =
        ((z-w)⁻¹ * (z-v)⁻¹ * (w-v)) * h z := by field_simp; ring
    rw [e,norm_mul,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (inv_sub_bound hd h'z hw) (inv_sub_bound hd h'z hv) (norm_nonneg _) (by positivity))
        (norm_nonneg _)) (norm_nonneg _)
  · simp [hz h'z]

theorem principalMap_injOn_far {h : ℂ → ℂ} (hi : Integrable h) (R : ℝ)
    (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → h z = 0) :
    ∃ S : ℝ, InjOn (fun z : ℂ => z + cauchyPotential h z) {z | S ≤ ‖z‖} := by
  let C := (1/Real.pi) * ∫ z : ℂ, ‖h z‖
  have hC : 0 ≤ C := by positivity
  let d := 1+C
  have hd : 0 < d := by positivity
  refine ⟨R+d,?_⟩
  intro w hw v hv eq
  have e : w-v = -(cauchyPotential h w-cauchyPotential h v) := by linear_combination eq
  have hh0 := cauchyPotential_far_lipschitz hi R hs hd w v hw hv
  rw [← show ‖w-v‖ = ‖cauchyPotential h w-cauchyPotential h v‖ by rw [e,norm_neg]] at hh0
  by_contra hn
  have hpos : 0 < ‖w-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have e' : (1:ℝ) ≤ C/(d^2) := by
    have hh : ‖w-v‖ ≤ (C/(d^2))*‖w-v‖ := by
      convert hh0 using 1
      unfold C
      field_simp [hd.ne']
    exact
      (mul_le_mul_iff_left₀ hpos).mp (by simpa [mul_comm] using hh)
  have hlt : C/(d^2) < 1 := (div_lt_one (sq_pos_of_pos hd)).mpr (by dsimp [d]; nlinarith)
  exact (not_lt_of_ge e') hlt

theorem principalMap_tendsto_infty {h : ℂ → ℂ} (hi : Integrable h) (R : ℝ)
    (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → h z = 0) :
    Tendsto (fun z : ℂ => z + cauchyPotential h z) (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro b
  let C := (1/Real.pi) * ∫ z : ℂ, ‖h z‖
  filter_upwards [eventually_cobounded_le_norm (max (R+1) (b+C))] with z hz
  have hb := cauchyPotential_far_bound hi R hs one_pos z ((le_max_left _ _).trans hz)
  simp only [inv_one,one_mul] at hb
  have h'' := norm_sub_norm_le z (-cauchyPotential h z)
  rw [sub_neg_eq_add,norm_neg] at h''
  have hC : ‖cauchyPotential h z‖ ≤ C := hb
  have hbound : b+C ≤ ‖z‖ := (le_max_right _ _).trans hz
  linarith

end Quasiconformal.AhlforsBers
end
