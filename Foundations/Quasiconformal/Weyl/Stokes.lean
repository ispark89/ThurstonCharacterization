/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.WeakLimit
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
/-! # Stokes' identity for compactly supported maps with finite difference energy

Translation invariance moves a difference quotient across a pairing.
Commutativity of translations gives the discrete identity at two independent
scales. Passing to the two limits in succession uses only weak L² convergence.
-/
open MeasureTheory Topology Filter
noncomputable section
namespace Surface.Weyl

variable {u v : ℂ → ℂ} {a b z : ℂ}

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_limit : Tendsto step atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall step_pos⟩
  unfold step
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem diff_continuous (cu : Continuous u) (a : ℂ) (n : ℕ) : Continuous (diff u a n) := by
  unfold diff
  fun_prop

theorem diff_limit (du : DifferentiableAt ℝ u z) (a : ℂ) :
    Tendsto (fun n => diff u a n z) atTop (𝓝 (fderiv ℝ u z a)) := by
  have d : HasDerivAt (fun t : ℝ => z + t • a) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add z
  have dd := du.hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp)
  have hl := dd.tendsto_slope_zero_right.comp step_limit
  simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, zero_smul, zero_add, add_zero, diff,
    Complex.real_smul, Complex.ofReal_inv] using hl

private theorem diff_weak (eu : Energy u) (cu : Continuous u)
    (du : ∀ᵐ z, DifferentiableAt ℝ u z) (ha : ‖a‖ = 1) :
    MemLp (fun z => fderiv ℝ u z a) 2 (volume : Measure ℂ) ∧
      ∀ h : ℂ → ℂ, MemLp h 2 (volume : Measure ℂ) →
        Tendsto (fun n => ∫ z, diff u a n z * h z)
          atTop (𝓝 (∫ z, fderiv ℝ u z a * h z)) := by
  obtain ⟨C,bd⟩ := eu a ha
  exact weak_L2 (fun n => (diff_continuous cu a n).aestronglyMeasurable)
    (du.mono fun _ d => diff_limit d a) bd

theorem Energy.memLp (eu : Energy u) (cu : Continuous u)
    (du : ∀ᵐ z, DifferentiableAt ℝ u z) (ha : ‖a‖ = 1) :
    MemLp (fun z => fderiv ℝ u z a) 2 (volume : Measure ℂ) :=
  (diff_weak eu cu du ha).1

theorem Energy.pair (eu : Energy u) (cu : Continuous u)
    (du : ∀ᵐ z, DifferentiableAt ℝ u z) (ha : ‖a‖ = 1)
    {h : ℂ → ℂ} (hh : MemLp h 2 (volume : Measure ℂ)) :
    Tendsto (fun n => ∫ z, diff u a n z * h z)
      atTop (𝓝 (∫ z, fderiv ℝ u z a * h z)) :=
  (diff_weak eu cu du ha).2 h hh

theorem diff_memLp (hu : MemLp u 2 (volume : Measure ℂ)) (a : ℂ) (n : ℕ) :
    MemLp (diff u a n) 2 (volume : Measure ℂ) :=
  ((hu.comp_measurePreserving (measurePreserving_add_right volume (step n • a))).sub hu).const_mul _

theorem diff_parts (hu : MemLp u 2 (volume : Measure ℂ))
    (hv : MemLp v 2 (volume : Measure ℂ)) (a : ℂ) (n : ℕ) :
    (∫ z, diff u a n z * v z) = ∫ z, diff v (-a) n z * u z := by
  let d := step n • a
  have i : Integrable (fun z => u (z + d) * v z) :=
    (hu.comp_measurePreserving (measurePreserving_add_right volume d)).integrable_mul hv
  have j : Integrable (fun z => v (z + -d) * u z) :=
    (hv.comp_measurePreserving (measurePreserving_add_right volume (-d))).integrable_mul hu
  have k : Integrable (fun z => u z * v z) := hu.integrable_mul hv
  have l : Integrable (fun z => v z * u z) := hv.integrable_mul hu
  have e : (∫ z, u (z + d) * v z) = ∫ z, v (z + -d) * u z := by
    rw [← integral_add_right_eq_self (fun z => v (z + -d) * u z) d]
    simp only [add_neg_cancel_right,mul_comm]
  simp_rw [diff, smul_neg, mul_assoc, sub_mul]
  rw [integral_const_mul, integral_const_mul, integral_sub i k, integral_sub j l, e]
  simp only [mul_comm]

private theorem commute (v : ℂ → ℂ) (a b : ℂ) (n m : ℕ) :
    diff (diff v b m) a n = diff (diff v a n) b m := by
  funext z
  simp only [diff, add_right_comm z (step n • a) (step m • b)]
  ring

private theorem diff_stokes (hu : MemLp u 2 (volume : Measure ℂ))
    (hv : MemLp v 2 (volume : Measure ℂ)) (a b : ℂ) (n m : ℕ) :
    (∫ z, diff v b m z * diff u a n z) = ∫ z, diff u (-b) m z * diff v (-a) n z := by
  rw [diff_parts hv (diff_memLp hu a n), commute, diff_parts (diff_memLp hu (-b) m) hv a n]
  simp only [mul_comm]

theorem stokes (cu : Continuous u) (cv : Continuous v)
    (su : HasCompactSupport u) (sv : HasCompactSupport v)
    (du : ∀ᵐ z, DifferentiableAt ℝ u z) (dv : ∀ᵐ z, DifferentiableAt ℝ v z)
    (eu : Energy u) (ev : Energy v) :
    (∫ z, fderiv ℝ u z 1 * fderiv ℝ v z Complex.I) =
      ∫ z, fderiv ℝ u z Complex.I * fderiv ℝ v z 1 := by
  have hu : MemLp u 2 (volume : Measure ℂ) := cu.memLp_of_hasCompactSupport su
  have hv : MemLp v 2 (volume : Measure ℂ) := cv.memLp_of_hasCompactSupport sv
  have ha : ‖(1 : ℂ)‖ = 1 := norm_one
  have hb := Complex.norm_I
  have na : ‖(-1 : ℂ)‖ = 1 := (norm_neg _).trans ha
  have nb : ‖-Complex.I‖ = 1 := (norm_neg _).trans hb
  have e (n : ℕ) :
      (∫ z, fderiv ℝ v z Complex.I * diff u 1 n z) =
        ∫ z, fderiv ℝ u z (-Complex.I) * diff v (-1) n z :=
    tendsto_nhds_unique_of_eventuallyEq (ev.pair cv dv hb (diff_memLp hu 1 n))
      (eu.pair cu du nb (diff_memLp hv (-1) n))
      (Eventually.of_forall (diff_stokes hu hv 1 Complex.I n))
  have e' (n : ℕ) :
      (∫ z, diff u 1 n z * fderiv ℝ v z Complex.I) =
        ∫ z, diff v (-1) n z * fderiv ℝ u z (-Complex.I) := by
    simpa only [mul_comm] using e n
  have lim := tendsto_nhds_unique_of_eventuallyEq
    (eu.pair cu du ha (ev.memLp cv dv hb)) (ev.pair cv dv na (eu.memLp cu du nb))
    (Eventually.of_forall e')
  simpa only [map_neg,neg_mul_neg,mul_comm] using lim

end Surface.Weyl
end
