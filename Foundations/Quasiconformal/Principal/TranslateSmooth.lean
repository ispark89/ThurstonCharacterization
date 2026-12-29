/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.TranslateWeak
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

/-- Spatial translation of a compactly supported C¹ field is C¹ in the sup norm. -/
theorem coeff_translates {f : ℂ → ℂ} (df : ContDiff ℝ 1 f) (sf : HasCompactSupport f) :
    ∃ A : ℂ → Coeff, ContDiff ℝ 1 A ∧ ∀ w, ∀ᵐ z : ℂ, A w z = f (z+w) := by
  have cf := df.continuous
  have cd := (contDiff_one_iff_fderiv.mp df).2
  have mf (w : ℂ) := memLp_add_translate (cf.memLp_top_of_hasCompactSupport sf volume) w
  let A (w : ℂ) := (mf w).toLp _
  have ea (w : ℂ) : ∀ᵐ z : ℂ, A w z = f (z+w) := (mf w).coeFn_toLp
  have md (w v : ℂ) := memLp_add_translate
    ((cd.clm_apply (continuous_const (y := v))).memLp_top_of_hasCompactSupport
      (sf.fderiv_apply ℝ v) volume) w
  let L (w : ℂ) : ℂ →ₗ[ℝ] Coeff :=
    { toFun := fun v => (md w v).toLp _
      map_add' := by
        intro v u
        apply Lp.ext
        filter_upwards [(md w (v+u)).coeFn_toLp,(md w v).coeFn_toLp,(md w u).coeFn_toLp,
          Lp.coeFn_add ((md w v).toLp _) ((md w u).toLp _)] with z h a b e
        rw [h,e,Pi.add_apply,a,b,map_add]
      map_smul' := by
        intro c v
        apply Lp.ext
        filter_upwards [(md w (c • v)).coeFn_toLp,(md w v).coeFn_toLp,
          Lp.coeFn_smul c ((md w v).toLp _)] with z h a e
        rw [h,RingHom.id_apply,e,Pi.smul_apply,a,map_smul] }
  let D (w : ℂ) := (L w).toContinuousLinearMap
  have ed (w v : ℂ) : ∀ᵐ z : ℂ, D w v z = fderiv ℝ f (z+w) v := (md w v).coeFn_toLp
  have uc := Metric.uniformContinuous_iff.mp ((sf.fderiv ℝ).uniformContinuous_of_continuous cd)
  have dA (w : ℂ) : HasFDerivAt A (D w) w := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
    intro ε he
    obtain ⟨δ,hd,bd⟩ := uc ε he
    filter_upwards [ball_mem_nhds (0:ℂ) hd] with v hv
    apply Lp.norm_le_of_ae_bound_top (mul_nonneg he.le (norm_nonneg v))
    filter_upwards [ea (w+v),ea w,ed w v,Lp.coeFn_sub (A (w+v)) (A w),
      Lp.coeFn_sub (A (w+v)-A w) (D w v)] with z a b c e g
    rw [g,Pi.sub_apply,e,Pi.sub_apply,a,b,c,← add_assoc]
    have s : z+w+v ∈ ball (z+w) δ := by simpa [mem_ball,dist_eq_norm] using hv
    have t := (convex_ball (z+w) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := fderiv ℝ f (z+w)) (fun x _ => ((contDiff_one_iff_fderiv.mp df).1 x).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => le_of_lt (show ‖fderiv ℝ f x - fderiv ℝ f (z+w)‖ < ε by
        rw [← dist_eq_norm]; exact bd (mem_ball.mp hx))) (mem_ball_self hd) s
    simpa using t
  refine ⟨A,contDiff_one_iff_fderiv.mpr ⟨fun w => (dA w).differentiableAt,?_⟩,ea⟩
  rw [show fderiv ℝ A = D from funext fun w => (dA w).fderiv]
  apply Metric.continuous_iff.mpr
  intro w ε he
  obtain ⟨δ,hd,bd⟩ := uc (ε/2) (half_pos he)
  refine ⟨δ,hd,fun y hy => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply ContinuousLinearMap.opNorm_le_bound _ (half_pos he).le
  intro v
  apply Lp.norm_le_of_ae_bound_top (mul_nonneg (half_pos he).le (norm_nonneg _))
  filter_upwards [ed y v,ed w v,Lp.coeFn_sub (D y v) (D w v)] with z a b e
  change ‖(D y v - D w v) z‖ ≤ _
  rw [e,Pi.sub_apply,a,b]
  change ‖(fderiv ℝ f (z+y) - fderiv ℝ f (z+w)) v‖ ≤ _
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  exact mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact (bd (by simpa using hy : dist (z+y) (z+w) < δ)).le)
    (norm_nonneg _)

end Quasiconformal.AhlforsBers
end
