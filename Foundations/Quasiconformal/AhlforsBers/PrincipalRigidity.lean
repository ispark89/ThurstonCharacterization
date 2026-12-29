/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.PrincipalWeakPlane
public import Foundations.Quasiconformal.AhlforsBers.PrincipalInfinity
public import Foundations.Quasiconformal.AhlforsBers.PolynomialDegree
public import Foundations.RiemannSurfaces.Cylinders.RegularLocus

@[expose] public section
/-! # Affine rigidity at infinity -/
open MeasureTheory Set Filter Topology Complex Metric Bornology Surface Thurston Thurston.Sphere Polynomial
open scoped ENNReal OnePoint Thurston.Sphere Manifold
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Beltrami

def extendAtInfinity (F : ℂ → ℂ) : Y → Y
  | ∞ => ∞
  | (z : ℂ) => ((F z : ℂ) : Y)

theorem extendAtInfinity_continuous (F : ℂ → ℂ) (hc : Continuous F)
    (h : Tendsto F (cobounded ℂ) (cobounded ℂ)) : Continuous (extendAtInfinity F) := by
  apply (OnePoint.continuous_iff _).mpr
  refine ⟨?_,OnePoint.continuous_coe.comp hc⟩
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  apply OnePoint.tendsto_coe_infty.comp
  rwa [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]

theorem entire_affine_of_proper_injOutside {G : ℂ → ℂ} (dG : Differentiable ℂ G)
    (proper : Tendsto G (cobounded ℂ) (cobounded ℂ)) {K : Set ℂ}
    (hK : IsCompact K) (hi : InjOn G Kᶜ) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, G z = a*z+b := by
  let H := extendAtInfinity G
  have hc := extendAtInfinity_continuous G dG.continuous proper
  have fin (z : ℂ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H (z:Y) := by
    apply (inCharts (p := (z:Y)) (q := (G z:Y)) (mem_chart_source _ _) (mem_chart_source _ _)).mpr
    refine ⟨hc.continuousAt,?_⟩
    rw [chart_coe,chart_coe,south_coe]
    have e : south ∘ H ∘ south.symm = G := by
      funext w
      exact south_coe _
    rw [e]
    exact dG _
  have hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H := by
    intro z
    induction z using OnePoint.rec with
    | coe w => exact fin w
    | infty =>
      apply RiemannSurface.Cylinders.removable_at hc.continuousAt
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy
      exact fin w
  obtain ⟨P,hP⟩ := polynomial_of_total_infty hol (fun z => by
    induction z using OnePoint.rec <;> simp [H,extendAtInfinity])
  have eq : ∀ z, G z = P.eval z := fun z => OnePoint.coe_injective (hP z)
  have hp : 0 < P.natDegree := by
    by_contra! hn
    have cp := eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)
    have e : G = fun _ => P.coeff 0 := by
      funext z
      rw [eq,cp,eval_C]
      rw [← cp]
    rw [e,← tendsto_norm_atTop_iff_cobounded] at proper
    obtain ⟨z,hz⟩ := (Filter.tendsto_atTop.mp proper (‖P.coeff 0‖+1)).exists
    simp at hz; linarith
  have hiP : InjOn P.eval Kᶜ := fun a ha b hb e => hi ha hb ((eq _).trans (e.trans (eq _).symm))
  obtain ⟨a,ha,b,h⟩ := Polynomial.natDegree_eq_one.mp (polynomial_natDegree_one_of_injOn_compl P hK hiP hp)
  exact ⟨a,b,ha,fun z => by rw [eq,← h,eval_add,eval_mul,eval_C,eval_X,eval_C]⟩

theorem diskCoeff_eq_of_support (R : ℝ) (μ : Coeff)
    (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → μ z = 0) : diskCoeff R μ = μ := by
  apply Lp.ext
  filter_upwards [diskForcing_ae ⊤ R μ,hs] with z e h
  change diskForcing ⊤ R μ z = μ z
  rw [e]
  by_cases hz : z ∈ ball (0:ℂ) R
  · simp [hz]
  · simp [hz,h hz]

end Quasiconformal.AhlforsBers
end
