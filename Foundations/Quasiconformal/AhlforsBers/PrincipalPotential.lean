/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.CauchyKernelApprox
public import Foundations.Quasiconformal.AhlforsBers.CauchySmooth
public import Foundations.Quasiconformal.AhlforsBers.MassWeak

@[expose] public section
/-! # Uniform convergence of compact-density Cauchy potentials. -/
open MeasureTheory Filter Set Topology Complex Metric
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

theorem cauchyError_memLp {r : ℝ} (hr : 0 < r) (q : ℝ) (hq : 1 ≤ q) (q2 : q < 2) :
    MemLp (cauchyError (r^2)) (ENNReal.ofReal q) volume := by
  have qp : 0 < q := by linarith
  apply (integrable_norm_rpow_iff (cauchyError_measurable _).aestronglyMeasurable
    (by simp [qp]) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal qp.le]
  apply (integrable_comp_smul_iff volume (fun z : ℂ => ‖cauchyError (r^2) z‖^q) hr.ne').mp
  simp_rw [cauchyError_scale hr,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    Real.mul_rpow (by positivity : 0 ≤ r⁻¹) (norm_nonneg _)]
  have h := (integrable_norm_rpow_iff (cauchyError_measurable 1).aestronglyMeasurable
    (by simp [qp]) ENNReal.ofReal_ne_top).mpr (cauchyError_one_memLp q hq q2)
  rw [ENNReal.toReal_ofReal qp.le] at h
  exact h.const_mul _

theorem cauchyError_moment_tendsto (q : ℝ) (q2 : q < 2) :
    Tendsto (fun r : ℝ => ∫ z : ℂ, ‖cauchyError (r^2) z‖^q) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r^(2-q) * ∫ z : ℂ, ‖cauchyError 1 z‖^q)
      (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const (0:ℝ) (2-q) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith : 2-q ≠ 0)] at ht
    simpa only [zero_mul] using (ht.mono_left nhdsWithin_le_nhds).mul_const
      (∫ z : ℂ, ‖cauchyError 1 z‖^q)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (cauchyError_moment_scale hr q).symm

def cauchyPotential (h : ℂ → ℂ) (w : ℂ) : ℂ :=
  -(1/(Real.pi:ℂ)) * ∫ z : ℂ, (z-w)⁻¹ * h z

theorem cauchyPotential_integrable {p q : ℝ} (hpq : p.HolderConjugate q)
    (q2 : q < 2) {h : ℂ → ℂ} (hh : MemLp h (ENNReal.ofReal p) volume)
    (R : ℝ) (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → h z = 0) (w : ℂ) :
    Integrable (fun z : ℂ => (z-w)⁻¹ * h z) := by
  let := hpq.symm.ennrealOfReal
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le⟩
  apply ((diskKernel_memLp R w hpq.symm.lt.le q2).integrable_mul hh).congr
  filter_upwards [hs] with z hz
  change diskKernel R w z * h z = _
  by_cases hw : z ∈ ball (0:ℂ) R
  · simp [diskKernel,hw]
  · simp [hz hw]

theorem cauchyPotential_approx_bound {p q : ℝ} (hpq : p.HolderConjugate q)
    (q2 : q < 2) {h : ℂ → ℂ} (hh : MemLp h (ENNReal.ofReal p) volume)
    (R : ℝ) (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → h z = 0)
    {r : ℝ} (hr : 0 < r) (w : ℂ) :
    dist (cauchySmooth (r^2) h w) (cauchyPotential h w) ≤
      (1/Real.pi) * ((∫ z : ℂ, ‖h z‖^p)^ (1/p) *
        (∫ z : ℂ, ‖cauchyError (r^2) z‖^q)^ (1/q)) := by
  have hi : Integrable h := memLp_one_iff_integrable.mp
    (memLp_of_diskSupport (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le) hh R hs)
  have hreg : Integrable (fun z : ℂ => cauchyReg (r^2) (z-w) * h z) :=
    hi.bdd_mul ((cauchyReg_differentiable (sq_pos_of_pos hr)).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z => norm_cauchyReg_le (sq_pos_of_pos hr) _)
  have hi' := cauchyPotential_integrable hpq q2 hh R hs w
  have he : dist (cauchySmooth (r^2) h w) (cauchyPotential h w) =
      (1/Real.pi) * ‖∫ z : ℂ, cauchyError (r^2) (z-w) * h z‖ := by
    rw [dist_eq_norm,cauchySmooth,cauchyPotential,← mul_sub,← integral_sub hreg hi',norm_mul]
    congr 1
    · rw [norm_neg,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    · congr 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      unfold cauchyError
      ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm : MemLp (fun z : ℂ => cauchyError (r^2) (z-w)) (ENNReal.ofReal q) volume := by
    simpa [sub_eq_add_neg] using memLp_add_translate (cauchyError_memLp hr q hpq.symm.lt.le q2) (-w)
  have b := integral_mul_norm_le_Lp_mul_Lq hpq hh hm
  have e : (∫ z : ℂ, ‖cauchyError (r^2) (z-w)‖^q) = ∫ z : ℂ, ‖cauchyError (r^2) z‖^q :=
    integral_sub_right_eq_self (fun z : ℂ => ‖cauchyError (r^2) z‖^q) w
  have eq : (fun z : ℂ => ‖cauchyError (r^2) (z-w) * h z‖) = fun z => ‖h z‖ * ‖cauchyError (r^2) (z-w)‖ := by
    funext z
    rw [norm_mul,mul_comm]
  rw [eq,← e]
  exact b

theorem cauchyPotential_uniform_limit {p q : ℝ} (hpq : p.HolderConjugate q)
    (q2 : q < 2) {h : ℂ → ℂ} (hh : MemLp h (ENNReal.ofReal p) volume)
    (R : ℝ) (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → h z = 0) :
    TendstoUniformly (fun r : ℝ => cauchySmooth (r^2) h) (cauchyPotential h) (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have hq : 0 < q := hpq.symm.pos
  have ht := cauchyError_moment_tendsto q q2
  have hr : Tendsto (fun r : ℝ => (∫ z : ℂ, ‖cauchyError (r^2) z‖^q)^(1/q))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1/q) (Or.inr (by positivity : 0 ≤ 1/q))).tendsto.comp ht
    rwa [Real.zero_rpow (by positivity : 0 < 1/q).ne'] at h
  have hb := (hr.const_mul ((∫ z : ℂ, ‖h z‖^p)^(1/p))).const_mul (1/Real.pi)
  simp only [mul_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds hδ),self_mem_nhdsWithin] with r hb hr w
  rw [dist_comm]
  exact (cauchyPotential_approx_bound hpq q2 hh R hs hr w).trans_lt hb

theorem cauchyPotential_continuous {p q : ℝ} (hpq : p.HolderConjugate q)
    (q2 : q < 2) {h : ℂ → ℂ} (hh : MemLp h (ENNReal.ofReal p) volume)
    (R : ℝ) (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → h z = 0) : Continuous (cauchyPotential h) := by
  have hi : Integrable h := memLp_one_iff_integrable.mp
    (memLp_of_diskSupport (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le) hh R hs)
  apply (cauchyPotential_uniform_limit hpq q2 hh R hs).continuous
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact cauchySmooth_continuous (sq_pos_of_pos hr) hi

end Quasiconformal.AhlforsBers
end
