/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.PrincipalMotion
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

theorem eval_continuous {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p)]
    (h : p.HolderConjugate q) (q2 : q < 2) (R : ℝ) (f : PlaneLp (ENNReal.ofReal p)) :
    Continuous (fun z => principalEval R z h.symm.lt.le q2 f) := by
  let g := (ball (0:ℂ) R).indicator (⇑f)
  have hg : MemLp g (ENNReal.ofReal p) volume := (Lp.memLp f).indicator measurableSet_ball.nullMeasurableSet
  have eq : (fun z => principalEval R z h.symm.lt.le q2 f) = cauchyPotential g := by
    funext z
    rw [principalEval_apply,cauchyPotential]
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ ball (0:ℂ) R <;> simp [diskKernel,g,hw,mul_comm]
  rw [eq]
  exact cauchyPotential_continuous h q2 hg R (ae_of_all volume fun z hz => indicator_of_notMem hz _)

theorem principal_compact {μ : Coeff} {ν : ℕ → Coeff} {R k : ℝ}
    (bd : ∀ n, ‖ν n‖ ≤ k) (mk : ‖μ‖ ≤ k) (kl : k < 1)
    (sn : ∀ n, Supported R (ν n)) (s : Supported R μ)
    (lim : ∀ᵐ z : ℂ, Tendsto (fun n => ν n z) atTop (𝓝 (μ z)))
    {S : Set ℂ} (cp : IsCompact S) :
    TendstoUniformlyOn (fun n => principalAt R (ν n)) (principalAt R μ) atTop S := by
  obtain ⟨θ,hθ,inst,con⟩ := exists_beurlingLp_contraction k kl ((norm_nonneg _).trans mk)
  let : Fact (1 ≤ ENNReal.ofReal (interpQ θ)) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (interpQ_one_le hθ)⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal (interpQ θ)) (ENNReal.ofReal (interpP θ)) :=
    (interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩).symm.ennrealOfReal
  let T := beurlingLp hθ
  let F := localizedDensity T R
  let E (z : ℂ) := principalEval (p := ENNReal.ofReal (interpP θ)) R z (interpQ_one_le hθ) (interpQ_lt_two hθ)
  have rep (v : Coeff) (b : ‖v‖ ≤ k) (z : ℂ) : z + E z (F v) = principalAt R v z :=
    principalCandidate_eq_principalPlane hθ R v (b.trans_lt kl)
      ((mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans_lt con) z
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun z : S => E z) (by
    intro f
    obtain ⟨M,hM⟩ := cp.exists_bound_of_continuousOn
      (eval_continuous (interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩) (interpQ_lt_two hθ) R f).continuousOn
    exact ⟨M,fun z => hM _ z.property⟩)
  have t : Tendsto (fun n => C * ‖F μ - F (ν n)‖) atTop (𝓝 0) := by
    simpa [F] using! ((tendsto_const_nhds (x:=F μ)).sub
      (density_stable T ENNReal.ofReal_ne_top bd mk sn s lim con)).norm.const_mul C
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [t.eventually (gt_mem_nhds he)] with n hn z hz
  rw [← rep μ mk,← rep _ (bd n),dist_add_left,dist_eq_norm,← map_sub]
  exact lt_of_le_of_lt (((E z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC ⟨z,hz⟩) (norm_nonneg _))) hn

end Quasiconformal.AhlforsBers
end
