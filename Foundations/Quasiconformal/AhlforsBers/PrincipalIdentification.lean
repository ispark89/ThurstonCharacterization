/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.PrincipalCandidate
public import Foundations.Quasiconformal.AhlforsBers.MRMTBridge
public import Foundations.Quasiconformal.AhlforsBers.PrincipalSobolev
public import Foundations.Quasiconformal.AhlforsBers.PrincipalInfinity
public import Foundations.Quasiconformal.AhlforsBers.PolynomialDegree
public import Foundations.RiemannSurfaces.Cylinders.RegularLocus

@[expose] public section
/-! # Identification of the principal weak solution with MRMT -/
open MeasureTheory Set Filter Topology Complex Metric Bornology Surface Thurston Thurston.Sphere Polynomial
open scoped ENNReal OnePoint Thurston.Sphere Manifold
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Beltrami

variable {θ : ℝ} [Fact (1 ≤ ENNReal.ofReal (interpP θ))]

theorem principalPlane_affine_actual (hθ : θ ∈ Ioo (0:ℝ) 1) (R : ℝ) (μ : Coeff)
    (small : ‖μ‖ < 1) (contract : ‖μ‖ * ‖beurlingLp hθ‖ < 1) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, principalPlane (localizedDensity beurlingL2 R μ) z =
      a * actualLocalized R μ z + b := by
  let ν : Disk := ⟨diskCoeff R μ,mem_ball_zero_iff.mpr ((diskCoeff_norm R μ).trans_lt small)⟩
  let g := planeSolution ν
  let f := localizedDensity beurlingL2 R μ
  let U := principalPlane f
  have d := principalPlane_factors hθ R μ small contract
  have h2 : ‖μ‖ * ‖beurlingL2‖ < 1 :=
    (mul_le_mul_of_nonneg_left beurlingL2_opNorm (norm_nonneg _)).trans_lt (by simpa using small)
  have hs := localizedDensity_support beurlingL2 R μ h2
  have hi : Integrable (⇑f) := memLp_one_iff_integrable.mp
    (memLp_of_diskSupport (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.memLp f) R hs)
  have hU : Tendsto U (cobounded ℂ) (cobounded ℂ) := principalMap_tendsto_infty hi R hs
  have hg : Tendsto g.symm (cobounded ℂ) (cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]; exact g.symm.toCocompactMap.cocompact_tendsto'
  obtain ⟨S,hS⟩ := principalMap_injOn_far hi R hs
  let K := g '' closedBall (0:ℂ) S
  have hK : IsCompact K := (isCompact_closedBall _ _).image g.continuous
  have inj : InjOn (U ∘ g.symm) Kᶜ := by
    intro x hx y hy e
    have out (z : ℂ) (hz : z ∈ Kᶜ) : g.symm z ∉ closedBall (0:ℂ) S :=
      fun h => hz ⟨g.symm z,h,g.apply_symm_apply z⟩
    apply g.symm.injective
    apply hS _ _ e
    · exact (lt_of_not_ge (fun h => out x hx (mem_closedBall_zero_iff.mpr h))).le
    · exact (lt_of_not_ge (fun h => out y hy (mem_closedBall_zero_iff.mpr h))).le
  obtain ⟨a,b,ha,h⟩ := entire_affine_of_proper_injOutside d (hU.comp hg) hK inj
  refine ⟨a,b,ha,fun z => ?_⟩
  have e := h (g z)
  change U (g.symm (g z)) = _ at e
  rw [g.symm_apply_apply] at e
  exact e


variable [Fact (1 ≤ ENNReal.ofReal (interpQ θ))]
  [ENNReal.HolderConjugate (ENNReal.ofReal (interpQ θ)) (ENNReal.ofReal (interpP θ))]

theorem principalCandidate_identify (hθ : θ ∈ Ioo (0:ℝ) 1) (R : ℝ) (μ : Coeff)
    (small : ‖μ‖ < 1) (contract : ‖μ‖ * ‖beurlingLp hθ‖ < 1) :
    (principalCandidate (beurlingLp hθ) R 1 (interpQ_one_le hθ) (interpQ_lt_two hθ) μ ≠
      principalCandidate (beurlingLp hθ) R 0 (interpQ_one_le hθ) (interpQ_lt_two hθ) μ) ∧
    ∀ w, normalizedCandidate (beurlingLp hθ) R w (interpQ_one_le hθ) (interpQ_lt_two hθ) μ =
      actualLocalized R μ w := by
  obtain ⟨a,b,ha,h⟩ := principalPlane_affine_actual hθ R μ small contract
  let F (w : ℂ) := principalCandidate (beurlingLp hθ) R w (interpQ_one_le hθ) (interpQ_lt_two hθ) μ
  have rep (w : ℂ) : F w = a * actualLocalized R μ w + b :=
    (principalCandidate_eq_principalPlane hθ R μ small contract w).trans (h w)
  obtain ⟨h0,h1⟩ := actualLocalized_anchors R μ small
  have e : F 1 - F 0 = a := by rw [rep,rep,h0,h1]; ring
  have ne : F 1 ≠ F 0 := sub_ne_zero.mp (by rw [e]; exact ha)
  refine ⟨ne,fun w => ?_⟩
  change (F w-F 0)/(F 1-F 0) = actualLocalized R μ w
  rw [e]
  apply (div_eq_iff ha).mpr
  rw [rep,rep,h0]
  ring

omit [Fact (1 ≤ ENNReal.ofReal (interpP θ))]
  [Fact (1 ≤ ENNReal.ofReal (interpQ θ))]
  [ENNReal.HolderConjugate (ENNReal.ofReal (interpQ θ)) (ENNReal.ofReal (interpP θ))] in
/-- Ahlfors–Bers analytic dependence for normalized point evaluation after
a fixed compact-support cutoff, at every point of the open L∞ unit ball. -/
theorem actualLocalized_analytic (R : ℝ) (w : ℂ) (μ : Coeff) (small : ‖μ‖ < 1) :
    AnalyticAt ℂ (fun ν => actualLocalized R ν w) μ := by
  obtain ⟨θ,hθ,_,hC⟩ := exists_sharp_interp_contraction ‖μ‖ small
  let : Fact (1 ≤ ENNReal.ofReal (interpP θ)) := ⟨interpP_one_le hθ⟩
  let : Fact (1 ≤ ENNReal.ofReal (interpQ θ)) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (interpQ_one_le hθ)⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal (interpQ θ)) (ENNReal.ofReal (interpP θ)) :=
    (interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩).symm.ennrealOfReal
  have contraction := (mul_le_mul_of_nonneg_left (beurlingLp_norm hθ) (norm_nonneg μ)).trans_lt hC
  have h := principalCandidate_identify hθ R μ small contraction
  apply (normalizedCandidate_analytic _ R w _ _ μ contraction h.1).congr
  have ev1 : ∀ᶠ ν : Coeff in 𝓝 μ, ‖ν‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds small)
  have ev2 : ∀ᶠ ν : Coeff in 𝓝 μ, ‖ν‖ * ‖beurlingLp hθ‖ < 1 :=
    (continuous_norm.mul continuous_const).continuousAt.eventually (gt_mem_nhds contraction)
  filter_upwards [ev1,ev2] with ν n k
  exact (principalCandidate_identify hθ R ν n k).2 w

theorem actualLocalized_derivative_zero (hθ : θ ∈ Ioo (0:ℝ) 1) (R : ℝ) (w : ℂ) :
    HasFDerivAt (fun ν => actualLocalized R ν w)
      ((cauchyEval w (interpQ_one_le hθ) (interpQ_lt_two hθ)).comp
        (diskForcing (ENNReal.ofReal (interpP θ)) R)) 0 := by
  apply (normalizedCandidate_derivative_cauchy (beurlingLp hθ) R w
    (interpQ_one_le hθ) (interpQ_lt_two hθ)).congr_of_eventuallyEq
  have ev1 : ∀ᶠ ν : Coeff in 𝓝 0, ‖ν‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  have ev2 : ∀ᶠ ν : Coeff in 𝓝 0, ‖ν‖ * ‖beurlingLp hθ‖ < 1 :=
    (continuous_norm.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [ev1,ev2] with ν n k
  exact ((principalCandidate_identify hθ R ν n k).2 w).symm


/-- The explicit integral form of the first variation at the origin. -/
theorem actualLocalized_fderiv_zero_apply (R : ℝ) (w : ℂ) (η : Coeff) :
    fderiv ℂ (fun ν => actualLocalized R ν w) 0 η =
      Teichmuller.Gardiner.rayVelocity (diskCoeff R η) w := by
  have hθ : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  let : Fact (1 ≤ ENNReal.ofReal (interpP (1/2))) := ⟨interpP_one_le hθ⟩
  let : Fact (1 ≤ ENNReal.ofReal (interpQ (1/2))) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (interpQ_one_le hθ)⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal (interpQ (1/2))) (ENNReal.ofReal (interpP (1/2))) :=
    (interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩).symm.ennrealOfReal
  rw [(actualLocalized_derivative_zero hθ R w).fderiv,ContinuousLinearMap.comp_apply]
  exact cauchyEval_diskForcing_eq_rayVelocity R w (interpQ_one_le hθ) (interpQ_lt_two hθ) η

theorem actualLocalized_analyticOnNhd (R : ℝ) (w : ℂ) :
    AnalyticOnNhd ℂ (fun ν => actualLocalized R ν w) (ball (0:Coeff) 1) :=
  fun μ hμ => actualLocalized_analytic R w μ (mem_ball_zero_iff.mp hμ)

end Quasiconformal.AhlforsBers
end
