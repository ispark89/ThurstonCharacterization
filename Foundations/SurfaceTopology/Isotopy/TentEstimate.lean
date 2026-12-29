/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Isotopy.Tent
public import Foundations.Quasiconformal.Weyl.AdmissibleEnergy
public import Foundations.Quasiconformal.Weyl.Stepanov

@[expose] public section
/-! # Uniform first variations for finite tent deformations

At a point where g is differentiable, every scalar tent composed with
g admits a pointwise Lipschitz bound. Stepanov's theorem gives a single
conull set on which postcomposition is real differentiable for all
displacements, with holomorphic dependence of its directional derivatives.
-/
open Set Filter Topology Metric MeasureTheory
open scoped NNReal
noncomputable section
namespace Surface.Tent
open Weyl

variable {ι : Type} [Fintype ι] {D : Set ℂ} {g : ℂ → ℂ} {R : ℝ}

private theorem lip_tent (R : ℝ) (p : ℂ) : LipschitzWith 1 (tent R p) := by
  apply LipschitzWith.max_const
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, sub_sub_sub_cancel_left, NNReal.coe_one, one_mul]
  exact (abs_dist_sub_le y x _).trans_eq (dist_comm y x)

private theorem tent_dist (R : ℝ) (p z w : ℂ) :
    dist (tent R p z : ℂ) (tent R p w : ℂ) ≤ dist z w := by
  have h := (lip_tent R p).dist_le_mul z w
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at h
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h

private theorem tent_diff (reg : Weyl.Admissible D g) (p : ℂ) (R : ℝ) :
    ∀ᵐ z : ℂ, z ∈ D → DifferentiableAt ℝ (fun x => (tent R p (g x) : ℂ)) z := by
  filter_upwards [reg.2.1,stepanov (fun x => (tent R p (g x) : ℂ))] with z dz h hz
  obtain ⟨C,hC,bd⟩ := (dz hz).isBigO_sub.exists_pos
  apply h
  refine ⟨C,hC,?_⟩
  filter_upwards [bd.bound] with y hy
  exact (tent_dist R p _ _).trans (by rwa [dist_eq_norm,dist_eq_norm])

private theorem tent_simultaneous (reg : Weyl.Admissible D g) (p : ι → ℂ) (R : ℝ) :
    ∀ᵐ z : ℂ, z ∈ D → ∀ d : ι → ℂ, HasFDerivAt (plane p R d ∘ g)
      (fderiv ℝ g z + ∑ i, ((R⁻¹ : ℝ) • d i) •
        fderiv ℝ (fun x => (tent R (p i) (g x) : ℂ)) z) z := by
  filter_upwards [reg.2.1, ae_all_iff.mpr (fun i => tent_diff reg (p i) R)]
    with z dz dt hz d
  have tot := (dz hz).hasFDerivAt.add (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (dt i hz).hasFDerivAt.mul_const ((R⁻¹ : ℝ) • d i)))
  simpa only [Function.comp_def,plane,Complex.real_smul,Pi.add_def] using tot

private theorem error_estimate (p : ι → ℂ) (hr : 0 < R) (d : ι → ℂ) (z w : ℂ) :
    ‖plane p R d z - plane p R d w - (z - w)‖ ≤ R⁻¹ * size d * ‖z - w‖ := by
  rw [plane,plane,add_sub_add_comm,add_sub_cancel_left,← Finset.sum_sub_distrib,
    size,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have bound := (lip_tent R (p i)).dist_le_mul z w
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at bound
  rw [← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),mul_comm]
  exact mul_le_mul_of_nonneg_left bound (by positivity)


private theorem diff_estimate (p : ι → ℂ) (hr : 0 < R) (d : ι → ℂ)
    (g : ℂ → ℂ) (z a : ℂ) (n : ℕ) :
    ‖diff (plane p R d ∘ g) a n z - diff g a n z‖ ≤ R⁻¹ * size d * ‖diff g a n z‖ := by
  simp only [diff,Function.comp_apply,← mul_sub,norm_mul]
  rw [mul_left_comm (R⁻¹ * size d)]
  exact mul_le_mul_of_nonneg_left (error_estimate p hr d _ _) (norm_nonneg _)

/-- For almost every base point, the directional derivative is holomorphic
in the displacements, with a relative error estimate uniform in the direction. -/
theorem post_deriv (op : IsOpen D) (reg : Weyl.Admissible D g) (p : ι → ℂ) (hr : 0 < R) :
    ∀ᵐ z : ℂ ∂volume.restrict D, ∀ a : ℂ,
      (Differentiable ℂ (fun d : ι → ℂ => fderiv ℝ (plane p R d ∘ g) z a)) ∧
      ∀ d, ‖fderiv ℝ (plane p R d ∘ g) z a - fderiv ℝ g z a‖ ≤
        R⁻¹ * size d * ‖fderiv ℝ g z a‖ := by
  apply (ae_restrict_iff' op.measurableSet).mpr
  filter_upwards [reg.2.1,tent_simultaneous reg p R] with z dz dt hz a
  constructor
  · have e (d : ι → ℂ) := (dt hz d).fderiv
    simp [e, Complex.real_smul]
    fun_prop
  intro d
  have h := diff_limit (dz hz) a
  have t := diff_limit (dt hz d).differentiableAt a
  exact le_of_tendsto_of_tendsto ((t.sub h).norm) (h.norm.const_mul _)
    (Eventually.of_forall (diff_estimate p hr d g z a))

/-- A global Lipschitz perturbation of the identity preserves the local
difference-energy estimate. The differentiability assertion comes from
the finite family of scalar tent functions. -/
theorem post_admissible (op : IsOpen D) (reg : Weyl.Admissible D g)
    (p : ι → ℂ) (hr : 0 < R) (d : ι → ℂ) :
    Weyl.Admissible D (plane p R d ∘ g) := by
  have c : Continuous (plane p R d) := by unfold plane tent; fun_prop
  have ct := c.comp_continuousOn reg.1
  refine ⟨ct,(tent_simultaneous reg p R).mono fun _ t hz => (t hz d).differentiableAt,?_⟩
  intro s cp sub a ha
  obtain ⟨C,bd⟩ := reg.2.2 s cp sub a ha
  let L := R⁻¹ * size d + 1
  refine ⟨L^2*C,?_⟩
  obtain ⟨δ,h,inc⟩ := cp.exists_cthickening_subset_open op sub
  filter_upwards [bd,step_limit.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds h)] with n hn sm
  have sh (z) (hz : z ∈ s) : z + step n • a ∈ D := by
    apply inc
    apply mem_cthickening_of_dist_le _ z _ s hz
    rw [add_comm,dist_add_self_left,norm_smul,ha,mul_one,Real.norm_of_nonneg (step_pos n).le]
    exact sm.le
  have ei {u : ℂ → ℂ} (cu : ContinuousOn u D) :
      Integrable (fun z => ‖diff u a n z‖ ^ 2) (volume.restrict s) := by
    have co : ContinuousOn (diff u a n) s :=
      ((cu.comp (continuous_id.add continuous_const).continuousOn sh).sub (cu.mono sub)).const_mul _
    exact (co.norm.pow 2).integrableOn_compact cp
  apply le_trans (integral_mono_ae (ei ct) ((ei reg.1).const_mul (L^2)) ?_)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)
  · apply Eventually.of_forall
    intro z
    dsimp only
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have aux := norm_sub_le (diff (plane p R d ∘ g) a n z - diff g a n z) (-(diff g a n z))
    rw [sub_neg_eq_add, sub_add_cancel,norm_neg] at aux
    unfold L
    rw [add_mul,one_mul]
    exact aux.trans (add_le_add_left (diff_estimate p hr d g z a n) _)

end Surface.Tent
end

