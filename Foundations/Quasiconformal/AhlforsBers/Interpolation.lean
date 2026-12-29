/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
/-! # Finite simple-function form of the Riesz–Thorin argument

A matrix represents the restriction of a bilinear pairing to two
finite measurable partitions. We keep the weights (the measures of
the atoms) explicitly, and prove the three-lines estimate for these
finite forms. This is the interpolation step of Ahlfors–Bers Lemma 4;
the extension to all Lᵖ vectors is a separate density argument. -/
open Complex Set Filter Topology
open scoped BigOperators
noncomputable section
namespace Quasiconformal.AhlforsBers

/-- A complex power family interpolating one nonzero coordinate.
The zero coordinate is kept identically zero. -/
def interpCoordinate (x : ℂ) (p p₀ p₁ : ℝ) (z : ℂ) : ℂ :=
  if x = 0 then 0 else
    (x / (‖x‖ : ℂ)) *
      Complex.exp ((Real.log ‖x‖ : ℂ) * (p : ℂ) *
        ((1-z)/(p₀:ℂ) + z/(p₁:ℂ)))

theorem interpCoordinate_differentiable (x : ℂ) (p p₀ p₁ : ℝ) :
    Differentiable ℂ (interpCoordinate x p p₀ p₁) := by
  by_cases h : x = 0
  · rw [show interpCoordinate x p p₀ p₁ = fun _ => 0 by funext z; simp [interpCoordinate,h]]
    exact differentiable_const _
  · unfold interpCoordinate
    simp only [ite_eq_right h]
    fun_prop

private theorem exponent_re (p p₀ p₁ : ℝ) (z : ℂ) :
    ((p:ℂ) * ((1-z)/(p₀:ℂ) + z/(p₁:ℂ))).re =
      p*((1-z.re)/p₀+z.re/p₁) := by
  simp [Complex.mul_re,Complex.div_ofReal_re,Complex.sub_re,Complex.add_re]

theorem interpCoordinate_norm (x : ℂ) (hx : x ≠ 0) (p p₀ p₁ : ℝ) (z : ℂ) :
    ‖interpCoordinate x p p₀ p₁ z‖ =
      ‖x‖ ^ (p*((1-z.re)/p₀+z.re/p₁)) := by
  have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [interpCoordinate,ite_eq_right hx,norm_mul,norm_div,Complex.norm_real,
    Real.norm_of_nonneg h.le,div_self h.ne',one_mul,Complex.norm_exp,
    mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    exponent_re,Real.rpow_def_of_pos h]

/-- The normalized power at either vertical boundary has the prescribed
moment, including zero coordinates. -/
theorem interpCoordinate_moment (x : ℂ) {p p₀ p₁ r : ℝ} (hp : 0 < p)
    (hr : 0 < r) (z : ℂ)
    (he : p*((1-z.re)/p₀+z.re/p₁)*r = p) :
    ‖interpCoordinate x p p₀ p₁ z‖ ^ r = ‖x‖ ^ p := by
  by_cases hx : x = 0
  · simp [interpCoordinate,hx,Real.zero_rpow hp.ne',Real.zero_rpow hr.ne']
  rw [interpCoordinate_norm x hx,← Real.rpow_mul (norm_nonneg _),he]

theorem interpCoordinate_center (x : ℂ) {p p₀ p₁ θ : ℝ}
    (he : p*((1-θ)/p₀+θ/p₁)=1) :
    interpCoordinate x p p₀ p₁ (θ:ℂ) = x := by
  by_cases hx : x = 0
  · simp [interpCoordinate,hx]
  have n : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have e : (p:ℂ)*((1-(θ:ℂ))/(p₀:ℂ)+(θ:ℂ)/(p₁:ℂ))=1 := by exact_mod_cast he
  rw [interpCoordinate,ite_eq_right hx,mul_assoc,e,mul_one,← Complex.ofReal_exp,
    Real.exp_log n,div_mul_cancel₀ _ (by exact_mod_cast n.ne')]

/-- Each entire coordinate family is uniformly bounded on the closed strip
by the maximum of its two boundary moduli. -/
theorem interpCoordinate_bound (x : ℂ) {p p₀ p₁ : ℝ}

    (z : ℂ) (hz : z ∈ HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖interpCoordinate x p p₀ p₁ z‖ ≤ max (‖x‖ ^ (p/p₀)) (‖x‖ ^ (p/p₁)) := by
  by_cases hx : x = 0
  · simp only [interpCoordinate,hx,ite_true,norm_zero]
    exact le_max_of_le_left (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ 0) _)
  rw [interpCoordinate_norm x hx]
  have h : z.re ∈ Icc (0:ℝ) 1 := hz
  have ea : p*((1-z.re)/p₀+z.re/p₁) = (1-z.re)*(p/p₀)+z.re*(p/p₁) := by ring
  rw [ea]
  have lo : min (p/p₀) (p/p₁) ≤ (1-z.re)*(p/p₀)+z.re*(p/p₁) := by
    calc
      _ = (1-z.re)*min (p/p₀) (p/p₁)+z.re*min (p/p₀) (p/p₁) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr h.2))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) h.1)
  have hi : (1-z.re)*(p/p₀)+z.re*(p/p₁) ≤ max (p/p₀) (p/p₁) := by
    calc
      _ ≤ (1-z.re)*max (p/p₀) (p/p₁)+z.re*max (p/p₀) (p/p₁) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr h.2))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h.1)
      _ = _ := by ring
  by_cases h' : 1 ≤ ‖x‖
  · apply (Real.rpow_le_rpow_of_exponent_le h' hi).trans
    rcases le_total (p/p₀) (p/p₁) with hh|hh
    · rw [max_eq_right hh]; exact le_max_right _ _
    · rw [max_eq_left hh]; exact le_max_left _ _
  · apply (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hx) (le_of_not_ge h') lo).trans
    rcases le_total (p/p₀) (p/p₁) with hh|hh
    · rw [min_eq_left hh]; exact le_max_left _ _
    · rw [min_eq_right hh]; exact le_max_right _ _

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def weightedMoment (w : ι → ℝ) (p : ℝ) (x : ι → ℂ) : ℝ :=
  ∑ i, w i * ‖x i‖ ^ p

def matrixForm (A : ι → κ → ℂ) (x : ι → ℂ) (y : κ → ℂ) : ℂ :=
  ∑ i, ∑ j, A i j * x i * y j

/-- Riesz–Thorin on finite weighted moment unit balls. The two independent
test vectors model the input and dual simple-function partitions. -/
theorem matrixForm_interpolate (A : ι → κ → ℂ) (a : ι → ℝ) (b : κ → ℝ)
    {p p₀ p₁ q q₀ q₁ θ M₀ M₁ : ℝ}
    (hp : 0 < p) (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hq : 0 < q) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hθ : θ ∈ Icc (0:ℝ) 1)
    (ep : p*((1-θ)/p₀+θ/p₁)=1) (eq : q*((1-θ)/q₀+θ/q₁)=1)
    (H₀ : ∀ x y, weightedMoment a p₀ x ≤ 1 → weightedMoment b q₀ y ≤ 1 →
      ‖matrixForm A x y‖ ≤ M₀)
    (H₁ : ∀ x y, weightedMoment a p₁ x ≤ 1 → weightedMoment b q₁ y ≤ 1 →
      ‖matrixForm A x y‖ ≤ M₁)
    (x : ι → ℂ) (y : κ → ℂ) (hx : weightedMoment a p x ≤ 1)
    (hy : weightedMoment b q y ≤ 1) :
    ‖matrixForm A x y‖ ≤ M₀^(1-θ)*M₁^θ := by
  classical
  let X (z : ℂ) (i : ι) := interpCoordinate (x i) p p₀ p₁ z
  let Y (z : ℂ) (j : κ) := interpCoordinate (y j) q q₀ q₁ z
  let F (z : ℂ) := matrixForm A (X z) (Y z)
  have diff : Differentiable ℂ F := by
    unfold F matrixForm X Y
    apply Differentiable.fun_sum
    intro i _
    apply Differentiable.fun_sum
    intro j _
    exact ((differentiable_const _).mul (interpCoordinate_differentiable _ _ _ _)).mul
      (interpCoordinate_differentiable _ _ _ _)
  have bound : BddAbove ((norm ∘ F) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    let Xb (i : ι) := max (‖x i‖^(p/p₀)) (‖x i‖^(p/p₁))
    let Yb (j : κ) := max (‖y j‖^(q/q₀)) (‖y j‖^(q/q₁))
    refine ⟨∑ i, ∑ j, ‖A i j‖ * Xb i * Yb j, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change ‖F z‖ ≤ _
    unfold F matrixForm
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul,norm_mul]
    gcongr
    · exact interpCoordinate_bound _ z hz
    · exact interpCoordinate_bound _ z hz
  have edge₀ : ∀ z ∈ re ⁻¹' {0}, ‖F z‖ ≤ M₀ := by
    intro z hz
    have hz' : z.re = 0 := hz
    apply H₀
    · unfold weightedMoment X at *
      have he : p*((1-z.re)/p₀+z.re/p₁)*p₀ = p := by
        rw [hz']
        simp
        field_simp
      rw [show (∑ i, a i * ‖interpCoordinate (x i) p p₀ p₁ z‖ ^ p₀) =
        ∑ i, a i * ‖x i‖ ^ p by
          apply Finset.sum_congr rfl
          intro i _
          rw [interpCoordinate_moment (x i) hp hp₀ z he]]
      exact hx
    · unfold weightedMoment Y at *
      have he : q*((1-z.re)/q₀+z.re/q₁)*q₀ = q := by
        rw [hz']
        simp
        field_simp
      rw [show (∑ i, b i * ‖interpCoordinate (y i) q q₀ q₁ z‖ ^ q₀) =
        ∑ i, b i * ‖y i‖ ^ q by
          apply Finset.sum_congr rfl
          intro i _
          rw [interpCoordinate_moment (y i) hq hq₀ z he]]
      exact hy
  have edge₁ : ∀ z ∈ re ⁻¹' {1}, ‖F z‖ ≤ M₁ := by
    intro z hz
    have hz' : z.re = 1 := hz
    apply H₁
    · unfold weightedMoment X at *
      have he : p*((1-z.re)/p₀+z.re/p₁)*p₁ = p := by
        rw [hz']
        simp
        field_simp
      rw [show (∑ i, a i * ‖interpCoordinate (x i) p p₀ p₁ z‖ ^ p₁) =
        ∑ i, a i * ‖x i‖ ^ p by
          apply Finset.sum_congr rfl
          intro i _
          rw [interpCoordinate_moment (x i) hp hp₁ z he]]
      exact hx
    · unfold weightedMoment Y at *
      have he : q*((1-z.re)/q₀+z.re/q₁)*q₁ = q := by
        rw [hz']
        simp
        field_simp
      rw [show (∑ i, b i * ‖interpCoordinate (y i) q q₀ q₁ z‖ ^ q₁) =
        ∑ i, b i * ‖y i‖ ^ q by
          apply Finset.sum_congr rfl
          intro i _
          rw [interpCoordinate_moment (y i) hq hq₁ z he]]
      exact hy
  have center : F (θ:ℂ) = matrixForm A x y := by
    unfold F X Y
    simp_rw [interpCoordinate_center _ ep,interpCoordinate_center _ eq]
  have hz : (θ:ℂ) ∈ HadamardThreeLines.verticalClosedStrip 0 1 := by
    simpa [HadamardThreeLines.verticalClosedStrip] using hθ
  have result := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz
    (diff.diffContOnCl) bound edge₀ edge₁
  rw [center,Complex.ofReal_re] at result
  exact result

end Quasiconformal.AhlforsBers
end
