/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Analysis.Complex.RealDeriv
public import Foundations.Quasiconformal.AhlforsBers.LpExtension
public import Foundations.Quasiconformal.AhlforsBers.NormalizedDerivative

@[expose] public section
/-! # Actual near-two Beurling resolvent and its L² compatibility. -/
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

theorem interpP_gt_two {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) : 2 < interpP θ := by
  unfold interpP
  rw [lt_div_iff₀ (by linarith [hθ.2] : 0 < 2-θ)]
  linarith [hθ.1]

theorem interpQ_lt_two {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) : interpQ θ < 2 := by
  unfold interpQ
  rw [div_lt_iff₀ (by linarith [hθ.1] : 0 < 2+θ)]
  linarith [hθ.1]

theorem interpP_one_le {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) :
    1 ≤ ENNReal.ofReal (interpP θ) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [interpP_gt_two hθ])

theorem interpQ_one_le {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) : 1 ≤ interpQ θ :=
  (interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩).symm.lt.le

theorem memLp_of_diskSupport {p q : ℝ≥0∞} (hpq : q ≤ p)
    {f : ℂ → ℂ} (hf : MemLp f p volume) (R : ℝ)
    (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → f z = 0) :
    MemLp f q volume := by
  let : IsFiniteMeasure (volume.restrict (ball (0:ℂ) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hr : MemLp f q (volume.restrict (ball (0:ℂ) R)) :=
    (hf.restrict (s := ball 0 R)).mono_exponent hpq
  apply ((memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hr).ae_eq
  filter_upwards [hs] with z hz
  by_cases h : z ∈ ball (0:ℂ) R
  · simp [h]
  · simp [h,hz h]

variable {θ : ℝ} [Fact (1 ≤ ENNReal.ofReal (interpP θ))]
local notation "pθ" => ENNReal.ofReal (interpP θ)

theorem localizedDensity_memLp_two (hθ : θ ∈ Ioo (0:ℝ) 1) (R : ℝ) (μ : Coeff)
    (small : ‖μ‖ * ‖beurlingLp hθ‖ < 1) :
    MemLp (localizedDensity (beurlingLp hθ) R μ) 2 volume :=
  memLp_of_diskSupport (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (interpP_gt_two hθ).le)
    (Lp.memLp _) R (localizedDensity_support (beurlingLp hθ) R μ small)

theorem localizedDensity_agrees_two (hθ : θ ∈ Ioo (0:ℝ) 1) (R : ℝ) (μ : Coeff)
    (small : ‖μ‖ * ‖beurlingLp hθ‖ < 1) (unit : ‖μ‖ < 1) :
    localizedDensity (beurlingLp hθ) R μ =ᵐ[volume] localizedDensity beurlingL2 R μ := by
  let F := localizedDensity (beurlingLp hθ) R μ
  have h2 := localizedDensity_memLp_two hθ R μ small
  let H : PlaneLp 2 := h2.toLp (⇑F)
  have hH : MemLp H pθ volume := (Lp.memLp F).ae_eq h2.coeFn_toLp.symm
  let G : commonDomain pθ := ⟨H,hH⟩
  have e : commonEmbedding pθ G = F := by
    apply Lp.ext
    exact (commonEmbedding_ae pθ G).trans h2.coeFn_toLp
  have b := beurlingLp_agrees_ae hθ G
  rw [e] at b
  have s : ‖diskCoeff R μ‖ * ‖beurlingLp hθ‖ < 1 :=
    (mul_le_mul_of_nonneg_right (diskCoeff_norm R μ) (norm_nonneg _)).trans_lt small
  have s2 : ‖diskCoeff R μ‖ * ‖beurlingL2‖ < 1 := by
    calc
      _ ≤ ‖diskCoeff R μ‖ * 1 := mul_le_mul_of_nonneg_left beurlingL2_opNorm (norm_nonneg _)
      _ = ‖diskCoeff R μ‖ := mul_one _
      _ < 1 := (diskCoeff_norm R μ).trans_lt unit
  have eqF : F = multiplication pθ (diskCoeff R μ) (beurlingLp hθ F) + diskForcing pθ R μ :=
    density_equation (beurlingLp hθ) (diskCoeff R μ) (diskForcing pθ R μ) s
  have eqH : H = localizedDensity beurlingL2 R μ := by
    apply density_unique beurlingL2 (diskCoeff R μ) (diskForcing 2 R μ) H s2
    apply Lp.ext
    filter_upwards [h2.coeFn_toLp,b,
      multiplication_ae pθ (diskCoeff R μ) (beurlingLp hθ F),
      multiplication_ae 2 (diskCoeff R μ) (beurlingL2 H),
      Lp.coeFn_add (multiplication pθ (diskCoeff R μ) (beurlingLp hθ F)) (diskForcing pθ R μ),
      Lp.coeFn_add (multiplication 2 (diskCoeff R μ) (beurlingL2 H)) (diskForcing 2 R μ),
      diskForcing_ae pθ R μ,diskForcing_ae 2 R μ] with z hz bz mp m2 ap a2 fp f2
    have he := congrArg (fun x : PlaneLp pθ => x z) eqF
    change H z = _
    rw [hz,a2,Pi.add_apply,m2,← (show beurlingLp hθ F z = beurlingL2 H z from bz),f2,← fp,← mp,← Pi.add_apply,← ap,← he]
  rw [← eqH]
  exact h2.coeFn_toLp.symm

theorem localizedDensity_actual_analytic (hθ : θ ∈ Ioo (0:ℝ) 1)
    (R : ℝ) (μ : Coeff) (small : ‖μ‖ * beurlingFourConstant^θ < 1) :
    AnalyticAt ℂ (localizedDensity (beurlingLp hθ) R) μ :=
  localizedDensity_analytic (beurlingLp hθ) R μ
    ((mul_le_mul_of_nonneg_left (beurlingLp_norm hθ) (norm_nonneg μ)).trans_lt small)

theorem exists_beurlingLp_contraction (k : ℝ) (hk : k < 1) (kn : 0 ≤ k) :
    ∃ θ : ℝ, ∃ hθ : θ ∈ Ioo (0:ℝ) 1,
      ∃ inst : Fact (1 ≤ ENNReal.ofReal (interpP θ)),
      k * ‖@beurlingLp θ inst hθ‖ < 1 := by
  obtain ⟨θ,hθ,_,hs⟩ := exists_sharp_interp_contraction k hk
  let : Fact (1 ≤ ENNReal.ofReal (interpP θ)) := ⟨interpP_one_le hθ⟩
  exact ⟨θ,hθ,inferInstance,(mul_le_mul_of_nonneg_left (beurlingLp_norm hθ) kn).trans_lt hs⟩

end Quasiconformal.AhlforsBers
end
