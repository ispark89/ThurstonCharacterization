/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.AnalyticCompactness
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

theorem principal_approximation {μ : Coeff} {R k : ℝ} (rp : 0 < R)
    (sup : Supported R μ) (mk : ‖μ‖ < k) (kl : k < 1) :
    ∃ ν : ℕ → Coeff, (∀ n, ‖ν n‖ ≤ k ∧ Supported R (ν n) ∧
      ∃ m : ℂ → ℂ, ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧ ⇑(ν n) =ᵐ[volume] m) ∧
      (∀ᵐ z : ℂ, Tendsto (fun n => ν n z) atTop (𝓝 (μ z))) ∧
      (∀ S, IsCompact S → TendstoUniformlyOn (fun n => principalAt R (ν n)) (principalAt R μ) atTop S) ∧
      (∀ n, IsHomeomorph (principalAt R (ν n)) ∧ ContDiff ℝ 1 (principalAt R (ν n)) ∧
        ∀ z, ‖fderiv ℝ (principalAt R (ν n)) z‖^2 ≤
          ((1+k)/(1-k)) * jac (fderiv ℝ (principalAt R (ν n)) z)) := by
  obtain ⟨ν,b,lim⟩ := smooth_approx rp sup mk
  refine ⟨ν,b,lim,fun _ cp => principal_compact (fun n => (b n).1) mk.le kl
    (fun n => (b n).2.1) sup lim cp,fun n => ?_⟩
  obtain ⟨bn,sn,m,dm,cm,rep⟩ := b n
  have c : ContDiff ℝ 2 m := dm.of_le (by simp)
  have t := bn.trans_lt kl
  obtain ⟨home,d⟩ := principalPlane_homeomorph_C2 c cm rep t R sn
  obtain ⟨p,_,e,_⟩ := principalPlane_sharp c cm rep t R sn
  have kp : 1 ≤ (1+k)/(1-k) := by
    rw [le_div_iff₀ (sub_pos.mpr kl)]
    linarith [norm_nonneg μ]
  have le := (dil_le_iff t kp).mpr (bn.trans ((dil_le_iff kl kp).mp le_rfl))
  exact ⟨home,d,fun z => (e z).trans (mul_le_mul_of_nonneg_right le (p z).le)⟩

/-- The analytic measurable Riemann mapping theorem for coefficients supported
in a disk. The principal normalization is F(z) - z → 0 at infinity. -/
theorem compact_mrmt {μ : Coeff} {R : ℝ} (rp : 0 < R)
    (s : Supported R μ) (small : ‖μ‖ < 1) :
    let F := principalAt R μ
    IsHomeomorph F ∧ Admissible univ F ∧
    Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0) ∧
    ∀ᵐ z : ℂ, DifferentiableAt ℝ F z ∧
      dbar (fderiv ℝ F z) = μ z * dz (fderiv ℝ F z) ∧
      ‖fderiv ℝ F z‖^2 ≤ ((1+‖μ‖)/(1-‖μ‖)) * jac (fderiv ℝ F z) := by
  intro F
  have home := compact_principal_homeomorph rp s small
  obtain ⟨k,mk,kl⟩ := exists_between small
  obtain ⟨ν,_,_,lim,sm⟩ := principal_approximation rp s mk kl
  have kp : 0 < (1+k)/(1-k) := div_pos (by linarith [norm_nonneg μ]) (sub_pos.mpr kl)
  have ad := analytic_compactness kp home lim sm
  obtain ⟨θ,hθ,inst,con⟩ := exists_beurlingLp_contraction ‖μ‖ small (norm_nonneg _)
  let f := localizedDensity beurlingL2 R μ
  have h2 : ‖μ‖ * ‖beurlingL2‖ < 1 :=
    (mul_le_mul_of_nonneg_left beurlingL2_opNorm (norm_nonneg _)).trans_lt (by simpa using small)
  have hs := localizedDensity_support beurlingL2 R μ h2
  have hi : Integrable (⇑f) := memLp_one_iff_integrable.mp
    (memLp_of_diskSupport (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.memLp f) R hs)
  refine ⟨home,ad,?_,?_⟩
  · exact (potential_zero_at_infty hi R hs).congr' (Eventually.of_forall fun z =>
      (add_sub_cancel_left z (cauchyPotential f z)).symm)
  have h := ad.sobolev isOpen_univ
  have w := principalPlane_sobolev (interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩)
    (interpQ_lt_two hθ) f (localizedDensity_two_memLp hθ R μ small con) R hs
  have ex := weak_unique h.weakX w.weakX h.dx w.dx
  have ey := weak_unique h.weakY w.weakY h.dy w.dy
  have den := localizedDensity_eq_ae R μ small
  rw [diskCoeff_eq_of_support R μ s] at den
  filter_upwards [ad.2.1,ex,ey,den,ae_bound μ] with z d a b e l
  have eq : dbar (fderiv ℝ F z) = μ z * dz (fderiv ℝ F z) := by
    change fderiv ℝ F z 1 = 1 + (beurlingL2 f z + f z) at a
    change fderiv ℝ F z I = I + I * (beurlingL2 f z - f z) at b
    change f z = μ z * (1 + beurlingL2 f z) at e
    simp only [dbar,dz,a,b]
    ring_nf
    simp only [I_sq]
    linear_combination e
  refine ⟨d trivial,eq,?_⟩
  rw [exact_norm _ _ eq,jac_eq,eq,norm_mul,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr small)]
  have le := mul_le_mul_of_nonneg_right l (show 0 ≤ 2*(1+‖μ z‖)*‖dz (fderiv ℝ F z)‖^2 by positivity)
  linarith

end Quasiconformal.AhlforsBers
end
