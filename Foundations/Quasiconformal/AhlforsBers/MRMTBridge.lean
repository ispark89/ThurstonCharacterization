/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.NormalizedVariation
public import Foundations.Quasiconformal.AhlforsBers.NormalizedDerivative
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
/-! # Bridge from principal reconstruction to the genuine MRMT solution

The explicit remaining analytic hypotheses concern the actual
normalized MRMT solution's Wirtinger derivatives and Cauchy
representation after an affine normalization at infinity. The
operator proof then identifies its density and its normalized value.
No parameter-regularity assumption is used in this identification. -/
open Surface Thurston Thurston.Sphere MeasureTheory Set Filter Topology
open scoped ENNReal Thurston.Sphere OnePoint
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Beltrami

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
  [ENNReal.HolderConjugate (ENNReal.ofReal q) p]

/-- Actual normalized MRMT solution for the coefficient localized to
the disk. The solutionMap convention extends it outside the unit ball
by the identity. -/
def actualLocalized (R : ℝ) (μ : Coeff) (w : ℂ) : ℂ :=
  affine (solutionMap (diskCoeff R μ)).val w

theorem actualLocalized_equation (R : ℝ) (μ : Coeff) (small : ‖μ‖ < 1) :
    ∀ᵐ z : ℂ, dbar (fderiv ℝ (actualLocalized R μ) z) =
      diskCoeff R μ z * dz (fderiv ℝ (actualLocalized R μ) z) := by
  have h : diskCoeff R μ ∈ Metric.ball (0:Coeff) 1 :=
    mem_ball_zero_iff.mpr ((diskCoeff_norm R μ).trans_lt small)
  exact (at_center _ h).1.2.mono fun _ e => e.2

theorem actualLocalized_anchors (R : ℝ) (μ : Coeff) (small : ‖μ‖ < 1) :
    actualLocalized R μ 0 = 0 ∧ actualLocalized R μ 1 = 1 := by
  have h : diskCoeff R μ ∈ Metric.ball (0:Coeff) 1 :=
    mem_ball_zero_iff.mpr ((diskCoeff_norm R μ).trans_lt small)
  have n := (at_center _ h).2
  constructor
  · change south ((solutionMap (diskCoeff R μ)).val ((0:ℂ):Y)) = 0
    rw [n.1,south_coe]
  · change south ((solutionMap (diskCoeff R μ)).val ((1:ℂ):Y)) = 1
    rw [n.2.1,south_coe]

/-- Precise non-parameter hypotheses still needed from the singular
integral analysis: genuine affine-normalized derivative data and
the principal Cauchy integral representation. -/
structure PrincipalData (T : PlaneLp p →L[ℂ] PlaneLp p)
    (R : ℝ) (μ : Coeff) (hq : 1 ≤ q) (q2 : q < 2) where
  scale : ℂ
  translation : ℂ
  rho : PlaneLp p
  scale_ne : scale ≠ 0
  bar : ∀ᵐ z : ℂ, dbar (fderiv ℝ (actualLocalized R μ) z) = scale * rho z
  hol : ∀ᵐ z : ℂ, dz (fderiv ℝ (actualLocalized R μ) z) = scale * (1 + T rho z)
  representation : ∀ w : ℂ, actualLocalized R μ w =
    scale * (w + principalEval R w hq q2 rho) + translation

variable {T : PlaneLp p →L[ℂ] PlaneLp p}
variable {R : ℝ} {μ : Coeff} {hq : 1 ≤ q} {q2 : q < 2}

theorem PrincipalData.rho_eq (D : PrincipalData T R μ hq q2)
    (small : ‖μ‖ < 1) (contraction : ‖μ‖ * ‖T‖ < 1) :
    D.rho = localizedDensity T R μ := by
  apply density_unique T (diskCoeff R μ) (diskForcing p R μ) D.rho
    ((mul_le_mul_of_nonneg_right (diskCoeff_norm R μ) (norm_nonneg T)).trans_lt contraction)
  apply Lp.ext
  filter_upwards [D.bar,D.hol,actualLocalized_equation R μ small,
    multiplication_ae p (diskCoeff R μ) (T D.rho),
    Lp.coeFn_add (multiplication p (diskCoeff R μ) (T D.rho)) (diskForcing p R μ),
    diskForcing_ae ⊤ R μ,diskForcing_ae p R μ] with z b h e mulE addE cutoff forcing
  rw [addE,Pi.add_apply,mulE]
  have same : diskCoeff R μ z = diskForcing p R μ z := cutoff.trans forcing.symm
  apply mul_left_cancel₀ D.scale_ne
  rw [b,h] at e
  calc
    D.scale * D.rho z = diskCoeff R μ z * (D.scale * (1 + T D.rho z)) := e
    _ = D.scale * (diskCoeff R μ z * T D.rho z + diskForcing p R μ z) := by
      rw [← same]
      ring

/-- Uniqueness of the fixed point and the anchors characterize the
normalized candidate from the actual non-parametric data. -/
theorem PrincipalData.identify (D : PrincipalData T R μ hq q2)
    (small : ‖μ‖ < 1) (contraction : ‖μ‖ * ‖T‖ < 1) :
    (principalCandidate T R 1 hq q2 μ ≠ principalCandidate T R 0 hq q2 μ) ∧
      ∀ w : ℂ, normalizedCandidate T R w hq q2 μ = actualLocalized R μ w := by
  let F (w : ℂ) := principalCandidate T R w hq q2 μ
  have rep (w : ℂ) : actualLocalized R μ w = D.scale * F w + D.translation := by
    rw [D.representation w,D.rho_eq small contraction]
    rfl
  obtain ⟨h0,h1⟩ := actualLocalized_anchors R μ small
  have e0 : 0 = D.scale * F 0 + D.translation := h0.symm.trans (rep 0)
  have e1 : 1 = D.scale * F 1 + D.translation := h1.symm.trans (rep 1)
  have den : D.scale * (F 1 - F 0) = 1 := by linear_combination e0 - e1
  have ne : F 1 ≠ F 0 := by
    intro eq
    simp [eq] at den
  refine ⟨ne,fun w => ?_⟩
  change (F w - F 0) / (F 1 - F 0) = actualLocalized R μ w
  apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr
  apply mul_left_cancel₀ D.scale_ne
  calc
    D.scale * (F w - F 0) = actualLocalized R μ w := by
      rw [rep w]
      linear_combination e0
    _ = D.scale * (actualLocalized R μ w * (F 1 - F 0)) := by
      rw [mul_left_comm,den,mul_one]

/-- If the classical non-parametric reconstruction theorem is
established locally, the actual normalized point evaluation is
holomorphic. This is a theorem with explicit hypotheses, not an axiom. -/
theorem actualLocalized_analytic_of_data (T : PlaneLp p →L[ℂ] PlaneLp p)
    (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2) (μ : Coeff)
    (small : ‖μ‖ < 1) (contraction : ‖μ‖ * ‖T‖ < 1)
    (data : ∀ᶠ ν in 𝓝 μ, Nonempty (PrincipalData T R ν hq q2)) :
    AnalyticAt ℂ (fun ν => actualLocalized R ν w) μ := by
  obtain ⟨D⟩ := data.self_of_nhds
  have same := D.identify small contraction
  apply (normalizedCandidate_analytic T R w hq q2 μ contraction same.1).congr
  have ev1 : ∀ᶠ ν : Coeff in 𝓝 μ, ‖ν‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds small)
  have ev2 : ∀ᶠ ν : Coeff in 𝓝 μ, ‖ν‖ * ‖T‖ < 1 :=
    (continuous_norm.mul continuous_const).continuousAt.eventually (gt_mem_nhds contraction)
  filter_upwards [data,ev1,ev2] with ν d n k
  exact (d.some.identify n k).2 w

/-- At the origin, reconstruction transfers the verified normalized
Cauchy Fréchet derivative to the genuine normalized MRMT evaluation. -/
theorem actualLocalized_derivative_zero_of_data (T : PlaneLp p →L[ℂ] PlaneLp p)
    (R : ℝ) (w : ℂ) (hq : 1 ≤ q) (q2 : q < 2)
    (data : ∀ᶠ ν in 𝓝 (0:Coeff), Nonempty (PrincipalData T R ν hq q2)) :
    HasFDerivAt (fun ν => actualLocalized R ν w)
      ((cauchyEval w hq q2).comp (diskForcing p R)) 0 := by
  apply (normalizedCandidate_derivative_cauchy T R w hq q2).congr_of_eventuallyEq
  have ev1 : ∀ᶠ ν : Coeff in 𝓝 0, ‖ν‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  have ev2 : ∀ᶠ ν : Coeff in 𝓝 0, ‖ν‖ * ‖T‖ < 1 :=
    (continuous_norm.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [data,ev1,ev2] with ν d n k
  exact ((d.some.identify n k).2 w).symm

/-- For a coefficient ray supported in the disk, the localized
solution family is the very ray already defined in v78. -/
theorem actualLocalized_ray_eq (R : ℝ) (η : Coeff) (t : ℝ) (w : ℂ)
    (small : |t| * ‖diskCoeff R η‖ < 1) :
    actualLocalized R ((t:ℂ) • η) w =
      Teichmuller.Gardiner.rayAffine (diskCoeff R η) t w := by
  unfold actualLocalized
  rw [map_smul]
  change affine (solutionMap ((t:ℂ) • diskCoeff R η)).val w =
    affine (solutionMap (Teichmuller.Gardiner.rayCoeff (diskCoeff R η) t).val).val w
  rw [Teichmuller.Gardiner.rayCoeff_val small]

end Quasiconformal.AhlforsBers
end
