/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SpherePairing

@[expose] public section
/-! # The normalized Cauchy kernel on an arbitrary bounded affine coefficient

For a normalized punctured sphere the three-pole kernel itself is a
quadratic differential in the existing polynomial model. This avoids
requiring the unnormalized Cauchy integrals to be absolutely convergent
at infinity. The derivative of the MRMT solution is a separate theorem.
-/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Polynomial
open scoped Thurston.Sphere OnePoint
noncomputable section
namespace Teichmuller.Gardiner
open Surface.SphereQuadratic Surface.Beltrami
variable {P : Set Y}

open scoped Classical in
def kernelNodes (hp : P.Finite) (w : ℂ) : Finset ℂ :=
  (((nodes hp).erase 0).erase 1).erase w

/-- The polynomial numerator for the normalized three-pole kernel. -/
def kernelNumerator (hp : P.Finite) (w : ℂ) : ℂ[X] :=
  C (w*(w-1)) * ∏ a ∈ kernelNodes hp w, (X - C a)

theorem kernelNumerator_mem (hp : P.Finite) (hi : ∞ ∈ P)
    (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp) {w : ℂ}
    (hw : w ∈ nodes hp) (w0 : w ≠ 0) (w1 : w ≠ 1) :
    kernelNumerator hp w ∈ degreeLT ℂ (P.ncard-3) := by
  classical
  have h1' : (1:ℂ) ∈ (nodes hp).erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero,h1⟩
  have hw' : w ∈ ((nodes hp).erase 0).erase 1 :=
    Finset.mem_erase.mpr ⟨w1,Finset.mem_erase.mpr ⟨w0,hw⟩⟩
  have c0 := Finset.card_erase_add_one h0
  have c1 := Finset.card_erase_add_one h1'
  have cw := Finset.card_erase_add_one hw'
  have nc : P.ncard = (nodes hp).card + 1 := by rw [nodes_card hp,ite_eq_left hi]
  have d : (kernelNumerator hp w).natDegree = (kernelNodes hp w).card := by
    unfold kernelNumerator
    rw [natDegree_C_mul (mul_ne_zero w0 (sub_ne_zero.mpr w1)),natDegree_prod]
    · simp
    · intro a _
      exact X_sub_C_ne_zero a
  rw [mem_degreeLT]
  apply lt_of_le_of_lt degree_le_natDegree
  rw [Nat.cast_lt,d,nc]
  unfold kernelNodes
  omega

def kernelDifferential (hp : P.Finite) (hi : ∞ ∈ P)
    (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp) {w : ℂ}
    (hw : w ∈ nodes hp) (w0 : w ≠ 0) (w1 : w ≠ 1) : Q P :=
  ⟨kernelNumerator hp w,kernelNumerator_mem hp hi h0 h1 hw w0 w1⟩

theorem kernel_coeff (hp : P.Finite) (hi : ∞ ∈ P)
    (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp) {w : ℂ}
    (hw : w ∈ nodes hp) (w0 : w ≠ 0) (w1 : w ≠ 1) :
    ∀ᵐ z : ℂ, coeff (kernelDifferential hp hi h0 h1 hw w0 w1) z =
      w*(w-1)/(z*(z-1)*(z-w)) := by
  classical
  have h1' : (1:ℂ) ∈ (nodes hp).erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero,h1⟩
  have hw' : w ∈ ((nodes hp).erase 0).erase 1 :=
    Finset.mem_erase.mpr ⟨w1,Finset.mem_erase.mpr ⟨w0,hw⟩⟩
  have off : ∀ᵐ z : ℂ, z ∉ nodes hp :=
    ae_iff.mpr (by simpa using (nodes hp).finite_toSet.measure_zero (volume : Measure ℂ))
  filter_upwards [off] with z hz
  rw [coeff_nodes hp]
  change (kernelNumerator hp w).eval z / (∏ a ∈ nodes hp, (z-a)) = _
  simp only [kernelNumerator,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  have decomp : ∏ a ∈ nodes hp, (z-a) =
      (∏ a ∈ kernelNodes hp w, (z-a)) * (z*(z-1)*(z-w)) := by
    rw [← Finset.prod_erase_mul _ _ h0,← Finset.prod_erase_mul _ _ h1',
      ← Finset.prod_erase_mul _ _ hw']
    simp only [kernelNodes,sub_zero]
    ring
  have nez : (∏ a ∈ kernelNodes hp w, (z-a)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    have ha' : a ∈ nodes hp := by
      unfold kernelNodes at ha
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))
    exact sub_ne_zero.mpr fun eq => hz (eq.symm ▸ ha')
  rw [decomp,mul_comm (w*(w-1)),mul_div_mul_left _ _ nez]

/-- Absolute convergence of the normalized first-variation integral for
every L∞ coefficient, including coefficients without compact support. -/
theorem normalized_kernel_integrable (hp : P.Finite) (hi : ∞ ∈ P)
    (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp) {w : ℂ}
    (hw : w ∈ nodes hp) (μ : Coeff) :
    Integrable (fun z : ℂ => μ z * (w*(w-1)/(z*(z-1)*(z-w)))) := by
  by_cases w0 : w = 0
  · simp [w0]
  by_cases w1 : w = 1
  · simp [w1]
  let q := kernelDifferential hp hi h0 h1 hw w0 w1
  exact ((coeff_integrable hp q).mul_of_top_right (Lp.memLp μ)).congr
    ((kernel_coeff hp hi h0 h1 hw w0 w1).mono fun z e => congrArg (μ z * ·) e)

/-- Real annihilation of every quadratic differential implies complex
annihilation, by testing also its multiple by i. -/
theorem sphereTest_complex_zero (hp : P.Finite) (μ : Coeff)
    (hz : ∀ q : Q P, sphereTest μ q = 0) (q : Q P) :
    ∫ z : ℂ, μ z * coeff q z = 0 := by
  have integr := (coeff_integrable hp q).mul_of_top_right (Lp.memLp μ)
  have r := hz q
  have i := hz (Complex.I • q)
  simp only [sphereTest,test,one_mul] at r i
  have re : (∫ z : ℂ, μ z * coeff q z).re = 0 := by
    have rEq : (∫ z : ℂ, (μ z * coeff q z).re) =
        (∫ z : ℂ, μ z * coeff q z).re := integral_re integr
    linarith
  have e : (∫ z : ℂ, (μ z * coeff (Complex.I • q) z).re) =
      ∫ z : ℂ, -(μ z * coeff q z).im := by
    apply integral_congr_ae
    filter_upwards with z
    rw [coeff_smul,show μ z * (Complex.I * coeff q z) =
      Complex.I * (μ z * coeff q z) by ring]
    simp [Complex.mul_re]
  have iEq : (∫ z : ℂ, (μ z * coeff q z).im) =
      (∫ z : ℂ, μ z * coeff q z).im := integral_im integr
  rw [e,integral_neg,iEq] at i
  exact Complex.ext (by simpa using re) (by simp only [Complex.zero_im]; linarith)

/-- Vanishing of the infinitesimal pairing forces the normalized Cauchy
candidate at every marked point to be zero. No derivative of MRMT is
asserted here. -/
theorem normalized_kernel_zero (hp : P.Finite) (hi : ∞ ∈ P)
    (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp) {w : ℂ}
    (hw : w ∈ nodes hp) (μ : Coeff) (hz : ∀ q : Q P, sphereTest μ q = 0) :
    ∫ z : ℂ, μ z * (w*(w-1)/(z*(z-1)*(z-w))) = 0 := by
  by_cases w0 : w = 0
  · simp [w0]
  by_cases w1 : w = 1
  · simp [w1]
  let q := kernelDifferential hp hi h0 h1 hw w0 w1
  rw [← sphereTest_complex_zero hp μ hz q]
  exact integral_congr_ae ((kernel_coeff hp hi h0 h1 hw w0 w1).mono
    fun z e => congrArg (μ z * ·) e.symm)

end Teichmuller.Gardiner
end
