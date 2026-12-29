/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Cylinders.AnnulusLift
public import Foundations.Quasiconformal.Weyl.JacobianImage
public import Foundations.Quasiconformal.Principal.SharpPrincipal
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

def Supported (R : ℝ) (μ : Coeff) := ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → μ z = 0

theorem smooth_approx {μ : Coeff} {R k : ℝ} (rp : 0 < R) (sup : Supported R μ)
    (mk : ‖μ‖ < k) :
    ∃ ν : ℕ → Coeff, (∀ n, ‖ν n‖ ≤ k ∧ Supported R (ν n) ∧
      ∃ m : ℂ → ℂ, ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧ ⇑(ν n) =ᵐ[volume] m) ∧
      ∀ᵐ z : ℂ, Tendsto (fun n => ν n z) atTop (𝓝 (μ z)) := by
  let F := diskForcing 2 R μ
  have ef : ⇑F =ᵐ[volume] ⇑μ := by
    filter_upwards [diskForcing_ae 2 R μ,sup] with z e s
    exact e.trans (by by_cases h : z ∈ ball (0:ℂ) R <;> simp [h,s])
  obtain ⟨u,hu,tu⟩ := mem_closure_iff_seq_limit.mp
    (Lp.dense_hasCompactSupport_contDiff (by norm_num : (2:ℝ≥0∞) ≠ ⊤) F)
  obtain ⟨v,_,tv⟩ := (tendstoInMeasure_of_tendsto_Lp tu).exists_seq_tendsto_ae
  choose g eg cg dg using fun n => show ∃ g : ℂ → ℂ, ⇑(u (v n)) =ᵐ[volume] g ∧
    HasCompactSupport g ∧ ContDiff ℝ ∞ g from hu (v n)
  obtain ⟨a,ma,ak⟩ := exists_between mk
  let b : ContDiffBump (0:ℂ) := ⟨a,k,(norm_nonneg _).trans_lt ma,ak⟩
  obtain ⟨r,hr,tr⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let d (n : ℕ) : ContDiffBump (0:ℂ) :=
    ⟨R / (1+r n),R,div_pos rp (by linarith [tr.1 n]),div_lt_self rp (by linarith [tr.1 n])⟩
  let f (n : ℕ) (z : ℂ) := d n z • (b (g n z) • g n z)
  have df (n) : ContDiff ℝ ∞ (f n) :=
    (d n).contDiff.smul ((b.contDiff.comp (dg n)).smul (dg n))
  have sf (n) (z : ℂ) (hz : z ∉ ball (0:ℂ) R) : f n z = 0 := by
    unfold f
    rw [(d n).zero_of_le_dist (le_of_not_gt hz),zero_smul]
  have cf (n) : HasCompactSupport (f n) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) R)
    exact fun z hz => ball_subset_closedBall (by_contra fun h => hz (sf n z h))
  have bf (n z) : ‖f n z‖ ≤ k := by
    have hb : ‖b (g n z) • g n z‖ ≤ k := by
      by_cases h : ‖g n z‖ < k
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans h.le
      rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_gt h),zero_smul,norm_zero]
      exact (norm_nonneg _).trans mk.le
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (d n).nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (d n).le_one).trans hb
  have mem (n) : MemLp (f n) ⊤ volume := (df n).continuous.memLp_of_hasCompactSupport (cf n)
  let ν (n) : Coeff := (mem n).toLp _
  have eq (n) : ⇑(ν n) =ᵐ[volume] f n := (mem n).coeFn_toLp
  refine ⟨ν,fun n => ⟨Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans mk.le)
    ((eq n).mono fun z e => e.symm ▸ bf n z),?_,f n,df n,cf n,eq n⟩,?_⟩
  · exact (eq n).mono fun z e h => e.trans (sf n z h)
  filter_upwards [ae_all_iff.mpr eq,ae_all_iff.mpr eg,ef,tv,sup,ae_bound μ] with z e h l t s m
  by_cases hz : z ∈ ball (0:ℂ) R
  · have tg : Tendsto (fun n => g n z) atTop (𝓝 (μ z)) := by
      rw [← l]; exact t.congr' (Eventually.of_forall h)
    have td : Tendsto (fun n => R/(1+r n)) atTop (𝓝 R) := by
      simpa using! (tendsto_const_nhds (x:=R)).div (tendsto_const_nhds.add tr.2) (by norm_num : (1:ℝ)+0 ≠ 0)
    apply tg.congr'
    filter_upwards [td.eventually (lt_mem_nhds (mem_ball.mp hz)),
      tg.norm.eventually (gt_mem_nhds (m.trans_lt ma))] with n hn gn
    rw [e n]
    unfold f
    rw [(d n).one_of_mem_closedBall (mem_closedBall.mpr (le_of_lt hn)),one_smul,
      b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (le_of_lt gn)),one_smul]
  · rw [s hz]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((e n).trans (sf n z hz)).symm)

end Quasiconformal.AhlforsBers
end
