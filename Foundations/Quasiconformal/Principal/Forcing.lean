/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.TranslateSmooth
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

variable {θ : ℝ} [Fact (1 ≤ ENNReal.ofReal (interpP θ))]
local notation "pθ" => ENNReal.ofReal (interpP θ)

/-- The inhomogeneous equation for the logarithmic derivative uses an
independent forcing term. Solve in Lᵖ first and recover its L² representative. -/
theorem forced_density (hθ : θ ∈ Ioo (0:ℝ) 1) (R : ℝ) (μ σ : Coeff)
    (contract : ‖μ‖ * ‖beurlingLp hθ‖ < 1)
    (sm : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → μ z = 0)
    (ss : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → σ z = 0) :
    ∃ f : PlaneLp 2, MemLp f pθ volume ∧
      (∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → f z = 0) ∧
      ∀ᵐ z : ℂ, f z = μ z * beurlingL2 f z + σ z := by
  let T := beurlingLp hθ
  let b := diskForcing pθ R σ
  let F := density T μ b
  have eq : F = multiplication pθ μ (T F) + b := density_equation T μ b contract
  have e : ∀ᵐ z : ℂ, F z = μ z * T F z + σ z := by
    filter_upwards [multiplication_ae pθ μ (T F),Lp.coeFn_add (multiplication pθ μ (T F)) b,
      diskForcing_ae pθ R σ,ss] with z a c d s
    have hz := congrArg (fun g : PlaneLp pθ => g z) eq
    have bz : b z = σ z := by
      change diskForcing pθ R σ z = _
      rw [d]; by_cases h : z ∈ ball (0:ℂ) R <;> simp [h,s]
    exact hz.trans (c.trans (congrArg₂ (· + ·) a bz))
  have sup : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → F z = 0 := by
    filter_upwards [sm,ss,e] with z a b c h
    rw [c,a h,b h,zero_mul,add_zero]
  have m := memLp_of_diskSupport (q := 2)
    (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (interpP_gt_two hθ).le)
    (Lp.memLp F) R sup
  let f : PlaneLp 2 := m.toLp _
  have hf : MemLp f pθ volume := (Lp.memLp F).ae_eq m.coeFn_toLp.symm
  let g : commonDomain pθ := ⟨f,hf⟩
  have eg : commonEmbedding pθ g = F := Lp.ext ((commonEmbedding_ae pθ g).trans m.coeFn_toLp)
  have t := beurlingLp_agrees_ae hθ g
  rw [eg] at t
  refine ⟨f,hf,?_,?_⟩
  · filter_upwards [m.coeFn_toLp,sup] with z hz h n
    exact hz.trans (h n)
  filter_upwards [m.coeFn_toLp,e,t] with z hz h k
  exact hz.trans (h.trans (congrArg (fun a => μ z * a + σ z) k))

variable [Fact (1 ≤ ENNReal.ofReal (interpQ θ))]
  [ENNReal.HolderConjugate (ENNReal.ofReal (interpQ θ)) (ENNReal.ofReal (interpP θ))]

theorem forced_eval (hθ : θ ∈ Ioo (0:ℝ) 1) (R : ℝ) (μ σ : Coeff)
    (contract : ‖μ‖ * ‖beurlingLp hθ‖ < 1)
    (ss : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → σ z = 0)
    (f : PlaneLp 2) (hf : MemLp f pθ volume)
    (sf : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → f z = 0)
    (eq : ∀ᵐ z : ℂ, f z = μ z * beurlingL2 f z + σ z) :
    cauchyPotential f 0 = principalEval (p := pθ) R 0 (interpQ_one_le hθ) (interpQ_lt_two hθ)
      (density (beurlingLp hθ) μ (diskForcing pθ R σ)) := by
  let G : commonDomain pθ := ⟨f,hf⟩
  let F := commonEmbedding pθ G
  let T := beurlingLp hθ
  let b := diskForcing pθ R σ
  have e : F = density T μ b := by
    apply density_unique T μ b F contract
    apply Lp.ext
    filter_upwards [commonEmbedding_ae pθ G,beurlingLp_agrees_ae hθ G,eq,ss,
      diskForcing_ae pθ R σ,multiplication_ae pθ μ (T F),Lp.coeFn_add (multiplication pθ μ (T F)) b]
      with z a t h s d c g
    have bz : b z = σ z := by
      change diskForcing pθ R σ z = _
      rw [d]; by_cases k : z ∈ ball (0:ℂ) R <;> simp [k,s]
    exact (a.trans h).trans ((g.trans (congrArg₂ (· + ·) (c.trans (congrArg (μ z * ·) t)) bz)).symm)
  rw [← show F = density (beurlingLp hθ) μ (diskForcing pθ R σ) from e,
      principalEval_apply,cauchyPotential]
  congr 1
  apply integral_congr_ae
  filter_upwards [commonEmbedding_ae pθ G,sf] with z h s
  change F z = f z at h
  by_cases k : z ∈ ball (0:ℂ) R <;> simp [diskKernel,k,h,s,mul_comm]

end Quasiconformal.AhlforsBers
end
