/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.Duality
public import Foundations.TeichmullerSpaces.Gardiner.IntegralEquality
public import Foundations.Quasiconformal.Beltrami.BeltramiCoeff

@[expose] public section
/-! # The concrete polynomial cotangent pairing on a punctured sphere

Both the test integral and the norm use the existing Douady--Hubbard
normalization (twice the area). There is no assumption about the
derivative of the Beltrami solution map. -/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Teichmuller.Gardiner
open Surface.SphereQuadratic Surface.Beltrami
variable {P : Set Y}

theorem coeff_measurable (hp : P.Finite) (q : Q P) : Measurable (coeff q) := by
  rw [show coeff q = fun z => q.val.eval z / ∏ a ∈ nodes hp, (z-a) from funext (coeff_nodes hp q)]
  exact q.val.continuous.measurable.div
    (Finset.measurable_prod _ fun a _ => measurable_id.sub measurable_const)

theorem coeff_integrable (hp : P.Finite) (q : Q P) : Integrable (coeff q) :=
  (integrable_norm_iff (coeff_measurable hp q).aestronglyMeasurable).mp
    (External.simple_poles_integrable hp q)

private theorem test_integrable (hp : P.Finite) (q : Q P) (μ : Coeff) :
    Integrable (fun z => (μ z * coeff q z).re) :=
  ((coeff_integrable hp q).mul_of_top_right (Lp.memLp μ)).re

def sphereTest (μ : Coeff) (q : Q P) : ℝ := 2 * test q μ 1

theorem sphereTest_bound (hp : P.Finite) (μ : Coeff) (q : Q P) :
    |sphereTest μ q| ≤ ‖μ‖ * dhNorm q := by
  unfold sphereTest dhNorm test area
  simp only [one_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  rw [mul_left_comm ‖μ‖]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae (test_integrable hp q μ).abs
    ((External.simple_poles_integrable hp q).const_mul ‖μ‖)
  filter_upwards [ae_bound μ] with z hz
  calc
    |(μ z * coeff q z).re| ≤ ‖μ z * coeff q z‖ := Complex.abs_re_le_norm _
    _ = ‖μ z‖ * ‖coeff q z‖ := norm_mul _ _
    _ ≤ ‖μ‖ * ‖coeff q z‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)

/-- Sharpness of the cotangent inequality is attained by the measurable
phase even at the zeros, where the convention is to set it to zero. -/
theorem sphereTest_support (hp : P.Finite) (q : Q P) :
    ∃ μ : Coeff, ‖μ‖ ≤ 1 ∧ sphereTest μ q = dhNorm q := by
  by_cases hz : dhNorm q = 0
  · refine ⟨0,by simp,?_⟩
    have h := sphereTest_bound hp (0:Coeff) q
    rw [norm_zero,zero_mul] at h
    exact (abs_nonpos_iff.mp h).trans hz.symm
  let f := phase ∘ coeff q
  have m := (phase_test hp q hz).2
  have b : ∀ z, ‖f z‖ ≤ 1 := fun z => phase_bound _
  let hf : MemLp f ⊤ (volume : Measure ℂ) :=
    memLp_top_of_bound m.aestronglyMeasurable 1 (Eventually.of_forall b)
  let μ := hf.toLp f
  have ae : ⇑μ =ᵐ[volume] f := hf.coeFn_toLp
  refine ⟨μ,Lp.norm_le_of_ae_bound_top zero_le_one (ae.mono fun z h => h.symm ▸ b z),?_⟩
  unfold sphereTest dhNorm test area
  congr 1
  apply integral_congr_ae
  filter_upwards [ae] with z e
  rw [one_mul,e,show f z = phase (coeff q z) from rfl,phase_mul,Complex.ofReal_re]

/-- The DH norm (the same structure as cotangentGroup in SmoothDeformation)
is constructed here without importing the global Teichmüller metric. -/
@[instance_reducible] def sphereNormedGroup (hp : P.Finite) : NormedAddCommGroup (Q P) :=
  letI : Norm (Q P) := ⟨dhNorm⟩
  NormedAddCommGroup.ofCore (dhCore hp)

@[instance_reducible] def sphereNormedSpace (hp : P.Finite) :
    letI := sphereNormedGroup hp
    NormedSpace ℂ (Q P) :=
  letI := sphereNormedGroup hp
  NormedSpace.ofCore (dhCore hp)

section
variable (hp : P.Finite)
include hp

theorem sphereTest_q_add (μ : Coeff) (q r : Q P) :
    sphereTest μ (q+r) = sphereTest μ q + sphereTest μ r := by
  simp only [sphereTest,test,one_mul,coeff_add,mul_add,Complex.add_re]
  rw [integral_add (test_integrable hp q μ) (test_integrable hp r μ)]
  ring

theorem sphereTest_μ_add (μ ν : Coeff) (q : Q P) :
    sphereTest (μ+ν) q = sphereTest μ q + sphereTest ν q := by
  simp only [sphereTest,test,one_mul]
  rw [← mul_add,← integral_add (test_integrable hp q μ) (test_integrable hp q ν)]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add μ ν] with z hz
  simp only [hz,Pi.add_apply,add_mul,Complex.add_re]

omit hp in
theorem sphereTest_q_smul (μ : Coeff) (c : ℝ) (q : Q P) :
    sphereTest μ ((c:ℂ) • q) = c * sphereTest μ q := by
  simp only [sphereTest,test,one_mul,coeff_smul]
  have e : (∫ z : ℂ, (μ z * ((c:ℂ) * coeff q z)).re) =
      ∫ z : ℂ, c * (μ z * coeff q z).re := by
    apply integral_congr_ae
    filter_upwards with z
    rw [show μ z * ((c:ℂ) * coeff q z) = (c:ℂ)*(μ z * coeff q z) by ring]
    simp [Complex.mul_re]
  rw [e,integral_const_mul]
  ring

omit hp in
theorem sphereTest_μ_smul (μ : Coeff) (c : ℝ) (q : Q P) :
    sphereTest ((c:ℂ) • μ) q = c * sphereTest μ q := by
  simp only [sphereTest,test,one_mul]
  have e : (∫ z : ℂ, (((c:ℂ) • μ : Coeff) z * coeff q z).re) =
      ∫ z : ℂ, c * (μ z * coeff q z).re := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (c:ℂ) μ] with z hz
    rw [hz,Pi.smul_apply,smul_eq_mul,mul_assoc]
    simp [Complex.mul_re]
  rw [e,integral_const_mul]
  ring

omit hp in
theorem sphereFiniteDimensionalComplex : FiniteDimensional ℂ (Q P) :=
  FiniteDimensional.of_injective (Polynomial.degreeLTEquiv ℂ (P.ncard-3)).toLinearMap
    (Polynomial.degreeLTEquiv ℂ (P.ncard-3)).injective


def spherePairing :
    letI := sphereNormedGroup hp
    letI := sphereNormedSpace hp
    letI := NormedSpace.restrictScalars ℝ ℂ (Q P)
    Pairing Coeff (Q P) := by
  letI := sphereNormedGroup hp
  letI := sphereNormedSpace hp
  letI := NormedSpace.restrictScalars ℝ ℂ (Q P)
  letI : FiniteDimensional ℂ (Q P) := sphereFiniteDimensionalComplex
  letI : FiniteDimensional ℝ (Q P) := Module.Finite.trans ℂ (Q P)
  let L (μ : Coeff) : Q P →ₗ[ℝ] ℝ :=
    { toFun := sphereTest μ
      map_add' := sphereTest_q_add hp μ
      map_smul' := fun c q => sphereTest_q_smul μ c q }
  let A (μ : Coeff) : Q P →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (L μ)
  refine {
    eval := {toFun := A, map_add' := ?_, map_smul' := ?_}
    bound := sphereTest_bound hp
    support := sphereTest_support hp }
  · intro μ ν
    ext q
    exact sphereTest_μ_add hp μ ν q
  · intro c μ
    ext q
    exact sphereTest_μ_smul μ c q

end

/-- On the sphere the equality case of the norm pairing identifies
the coefficient pointwise with the polynomial quadratic direction. -/
theorem sphere_norming_phase (hp : P.Finite) (μ : Coeff) (q : Q P)
    (hq : dhNorm q = 1) (eq : sphereTest μ q = ‖μ‖) :
    ∀ᵐ z : ℂ, μ z = (‖μ‖:ℂ) * phase (coeff q z) := by
  have e : 2 * (∫ z : ℂ, (μ z * coeff q z).re) = ‖μ‖ := by
    simpa [sphereTest,test] using eq
  have hmass : 2*(∫ z : ℂ, ‖coeff q z‖) = 1 := hq
  have eq' : (∫ z : ℂ, (μ z * coeff q z).re) =
      ‖μ‖ * ∫ z : ℂ, ‖coeff q z‖ := by
    nlinarith [congrArg (fun x : ℝ => ‖μ‖*x) hmass]
  have nz : ∀ᵐ z : ℂ, coeff q z ≠ 0 :=
    (ae_iff.mpr ((eventually_cofinite.mp
      (coeff_regular hp q (by rw [hq]; norm_num))).measure_zero _)).mono fun _ h => h.2
  filter_upwards [integral_phase_equality (External.simple_poles_integrable hp q)
    (test_integrable hp q μ) (ae_bound μ) eq',nz] with z e n
  exact e n

/-- The sphere Hamilton--Krushkal conclusion for every bounded
coefficient, given minimality in its infinitesimal class. The cotangent
norm and support hypothesis do not need to be assumed. -/
theorem sphere_phase_of_infinitesimal_minimum (hp : P.Finite) (μ : Coeff)
    (positive : 0 < ‖μ‖)
    (minimum : ∀ ν : Coeff, (∀ q : Q P, sphereTest ν q = sphereTest μ q) →
      ‖μ‖ ≤ ‖ν‖) :
    ∃ q : Q P, dhNorm q = 1 ∧
      ∀ᵐ z : ℂ, μ z = (‖μ‖:ℂ) * phase (coeff q z) := by
  let := sphereNormedGroup hp
  let := sphereNormedSpace hp
  let := NormedSpace.restrictScalars ℝ ℂ (Q P)
  let : FiniteDimensional ℂ (Q P) := sphereFiniteDimensionalComplex
  let : FiniteDimensional ℝ (Q P) := Module.Finite.trans ℂ (Q P)
  let D := spherePairing hp
  have min' : ∀ ν : Coeff, D.eval ν = D.eval μ → ‖μ‖ ≤ ‖ν‖ := by
    intro ν eq
    apply minimum ν
    intro q
    exact congrArg (fun l : Q P →L[ℝ] ℝ => l q) eq
  obtain ⟨q,hq,eq⟩ := D.hamilton_differential μ positive min'
  exact ⟨q,hq,sphere_norming_phase hp μ q hq eq⟩


end Teichmuller.Gardiner
end
