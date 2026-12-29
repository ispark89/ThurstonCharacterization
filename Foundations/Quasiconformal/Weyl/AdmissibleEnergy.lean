/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.Stokes
public import Foundations.Quasiconformal.Weyl.Admissible
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
/-! # Closure of the local energy class under products and C¹ composition -/
open MeasureTheory Filter Topology Metric Set
noncomputable section
namespace Surface.Weyl

variable {D s : Set ℂ} {u v : ℂ → ℂ} {a z : ℂ} {n : ℕ}

private theorem shift_dist (ha : ‖a‖ = 1) (z : ℂ) (n : ℕ) :
    dist (z + step n • a) z = step n := by
  rw [add_comm, dist_add_self_left, norm_smul, ha, mul_one, Real.norm_of_nonneg (step_pos n).le]

private theorem shifted (cp : IsCompact s) (sub : s ⊆ D) (op : IsOpen D) (ha : ‖a‖ = 1) :
    ∃ t : Set ℂ, IsCompact t ∧ s ⊆ t ∧ t ⊆ D ∧
      ∀ᶠ n in atTop, ∀ z ∈ s, z + step n • a ∈ t := by
  obtain ⟨δ,d,inc⟩ := cp.exists_cthickening_subset_open op sub
  refine ⟨cthickening δ s,cp.cthickening,self_subset_cthickening _,inc,?_⟩
  filter_upwards [step_limit.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds d)]
    with n hn
  exact fun z hz => mem_cthickening_of_dist_le _ z _ s hz ((shift_dist ha z n).le.trans hn.le)

private theorem diff_on (cu : ContinuousOn u D) (sub : s ⊆ D)
    (shift : ∀ z ∈ s, z + step n • a ∈ D) : ContinuousOn (diff u a n) s :=
  ((cu.comp (continuous_id.add continuous_const).continuousOn shift).sub (cu.mono sub)).const_mul _

private theorem diff_sq (cu : ContinuousOn u D) (cp : IsCompact s) (sub : s ⊆ D)
    (shift : ∀ z ∈ s, z + step n • a ∈ D) :
    Integrable (fun z => ‖diff u a n z‖ ^ 2) (volume.restrict s) :=
  ((diff_on cu sub shift).norm.pow 2).integrableOn_compact cp

theorem Admissible.comp (op : IsOpen D) (hu : Admissible D u)
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) : Admissible D (φ ∘ u) := by
  have c := hφ.continuous.comp_continuousOn hu.1
  refine ⟨c,hu.2.1.mono fun z hz h => (hφ.differentiable one_ne_zero _).comp z (hz h),?_⟩
  intro s cp sub a ha
  obtain ⟨t,ct,st,td,ev⟩ := shifted cp sub op ha
  obtain ⟨L,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (ct.image_of_continuousOn (hu.1.mono td)) hφ.locallyLipschitz.locallyLipschitzOn
  obtain ⟨C,bd⟩ := hu.2.2 s cp sub a ha
  refine ⟨(L:ℝ)^2 * C,?_⟩
  filter_upwards [ev,bd] with n sh hn
  have inc := fun z (h : z ∈ s) => td (sh z h)
  have ei := diff_sq hu.1 cp sub inc
  have ci := diff_sq c cp sub inc
  apply le_trans (integral_mono_ae ci (ei.const_mul ((L:ℝ)^2)) ?_)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)
  · filter_upwards [ae_restrict_mem cp.measurableSet] with z hz
    have l := lip.dist_le_mul _ (mem_image_of_mem u (sh z hz)) _ (mem_image_of_mem u (st hz))
    rw [dist_eq_norm,dist_eq_norm] at l
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    simp only [diff,Function.comp_apply,norm_mul]
    rw [mul_left_comm (L:ℝ)]
    exact mul_le_mul_of_nonneg_left l (norm_nonneg _)

private theorem mul_point {x y : ℝ} (h : ‖u z‖ ≤ x) (k : ‖v (z + step n • a)‖ ≤ y) :
    ‖diff (fun w => u w * v w) a n z‖ ^ 2 ≤
      (2 * y^2) * ‖diff u a n z‖ ^ 2 + (2 * x^2) * ‖diff v a n z‖ ^ 2 := by
  have e : diff (fun w => u w * v w) a n z =
      diff u a n z * v (z + step n • a) + u z * diff v a n z := by unfold diff; ring
  rw [e]
  have bd := norm_add_le (diff u a n z * v (z + step n • a)) (u z * diff v a n z)
  rw [norm_mul, norm_mul] at bd
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (bd.trans
    (add_le_add (mul_le_mul_of_nonneg_left k (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)))) 2)
  nlinarith [sq_nonneg (‖diff u a n z‖ * y - x * ‖diff v a n z‖)]

theorem Admissible.mul (op : IsOpen D) (hu : Admissible D u) (hv : Admissible D v) :
    Admissible D (fun z => u z * v z) := by
  have c := hu.1.mul hv.1
  refine ⟨c,(hu.2.1.and hv.2.1).mono fun z hz h => (hz.1 h).mul (hz.2 h),?_⟩
  intro s cp sub a ha
  obtain ⟨t,ct,st,td,ev⟩ := shifted cp sub op ha
  obtain ⟨x,hx⟩ := cp.exists_bound_of_continuousOn (hu.1.mono sub)
  obtain ⟨y,hy⟩ := ct.exists_bound_of_continuousOn (hv.1.mono td)
  obtain ⟨C,bc⟩ := hu.2.2 s cp sub a ha
  obtain ⟨B,bb⟩ := hv.2.2 s cp sub a ha
  refine ⟨(2*y^2)*C + (2*x^2)*B,?_⟩
  filter_upwards [ev,bc,bb] with n sh hc hb
  have inc := fun z (h : z ∈ s) => td (sh z h)
  have ei := (diff_sq hu.1 cp sub inc).const_mul (2*y^2)
  have fi := (diff_sq hv.1 cp sub inc).const_mul (2*x^2)
  have ci := diff_sq c cp sub inc
  apply le_trans (integral_mono_ae ci (ei.add fi) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add ei fi, integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
      (mul_le_mul_of_nonneg_left hb (by positivity))
  · filter_upwards [ae_restrict_mem cp.measurableSet] with z hz
    exact mul_point (hx z hz) (hy _ (sh z hz))

theorem Admissible.smooth (op : IsOpen D) {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) :
    Admissible D φ := by
  have hi : Admissible D id := by
    refine ⟨continuousOn_id,Eventually.of_forall fun _ _ => differentiableAt_id,?_⟩
    intro s cp sub a ha
    refine ⟨(∫ _ : ℂ in s, (1:ℝ)),Eventually.of_forall fun n => ?_⟩
    have nz : (step n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (step_pos n).ne'
    simp only [diff,id_eq, add_sub_cancel_left,Complex.real_smul,inv_mul_cancel_left₀ nz,
      ha,one_pow,le_refl]
  exact hi.comp op hφ

end Surface.Weyl
end
