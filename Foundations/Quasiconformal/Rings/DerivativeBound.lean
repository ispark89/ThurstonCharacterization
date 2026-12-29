/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.RingArea
public import Foundations.Quasiconformal.Weyl.WeylJacobian
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
open Surface Surface.FiniteType
/-! # Analytic distortion at differentiability points of a ring map

At a differentiability point the rescaled image of a ball lies inside
any prescribed neighborhood of the linear image. The area of this
neighborhood tends to the area of the ellipse, also when the derivative
is singular. Combining this with the oscillation bound gives a uniform
bound strictly below one for the Beltrami ratio at points of nonnegative
Jacobian. The constant need not be optimal. -/
open Set Filter Topology Metric MeasureTheory Complex
open scoped Pointwise ENNReal
noncomputable section
namespace Quasiconformal.Rings
open Surface.Weyl Surface.Beltrami

private theorem det_jac (L : ℂ →L[ℝ] ℂ) : L.det = jac L := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, jac]
  ring

private theorem ellipse_bound {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {x : ℂ}
    (hf : HasFDerivAt f L x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, volume.real (f '' ball x (4*r)) ≤
      r^2 * volume.real (cthickening ε (L '' closedBall 0 4)) := by
  let T := cthickening ε (L '' closedBall 0 4)
  have comp : IsCompact T := ((isCompact_closedBall _ _).image L.continuous).cthickening
  obtain ⟨δ,hδ,approx⟩ := Metric.eventually_nhds_iff.mp
    (hf.isLittleO.bound (show 0 < ε/4 by positivity))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < δ/4 by positivity))] with r hr hδr
  change 0 < r at hr
  change r < δ/4 at hδr
  have incl : f '' ball x (4*r) ⊆ {f x} + r • T := by
    rintro _ ⟨y,hy,rfl⟩
    rw [mem_ball] at hy
    have err : ‖f y - f x - L (y - x)‖ ≤ (ε/4) * ‖y - x‖ :=
      approx (show dist y x < δ by linarith)
    rw [dist_eq_norm] at hy
    refine Set.mem_add.mpr ⟨f x,rfl,f y - f x,
      Set.mem_smul_set.mpr ⟨r⁻¹ • (f y - f x),?_,smul_inv_smul₀ hr.ne' _⟩,add_sub_cancel _ _⟩
    have u : r⁻¹ • (y-x) ∈ closedBall (0:ℂ) 4 := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
        inv_mul_le_iff₀ hr,mul_comm]
      exact hy.le
    apply closedBall_subset_cthickening (mem_image_of_mem L u)
    rw [mem_closedBall,dist_eq_norm,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr]
    exact err.trans (by nlinarith [mul_le_mul_of_nonneg_left hy.le he.le])
  have area : volume ({f x} + r • T) = ENNReal.ofReal (r ^ 2) * volume T := by
    rw [singleton_add, image_add_left, measure_preimage_add,Measure.addHaar_smul_of_nonneg volume hr.le,
      finrank_real_complex]
  have fin : volume ({f x} + r • T) ≠ ⊤ := by
    rw [area]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top comp.measure_lt_top.ne
  refine (measureReal_mono incl fin).trans_eq ?_
  rw [measureReal_def,area,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

private theorem deriv_area {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {x : ℂ}
    {C : ℝ} (hC : 0 < C) (hf : HasFDerivAt f L x)
    (osc : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y : ℂ, dist y x ≤ r →
      dist (f y) (f x)^2 ≤ C * volume.real (f '' ball x (4*r))) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖L v‖ ^ 2 ≤ C * volume.real (L '' closedBall 0 4) := by
  have d : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have dd := hf.comp_hasDerivAt_of_eq 0 d (by simp)
  have lim : Tendsto (fun r : ℝ => r⁻¹ • (f (x + r • v) - f x)) (𝓝[>] 0) (𝓝 (L v)) := by
    simpa only [Function.comp_def,zero_add,zero_smul,add_zero] using dd.tendsto_slope_zero_right
  let T := L '' closedBall 0 4
  have comp : IsCompact T := (isCompact_closedBall _ _).image L.continuous
  have shr : Tendsto (fun ε => volume.real (cthickening ε T)) (𝓝[>] 0) (𝓝 (volume.real T)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((ENNReal.tendsto_toReal comp.measure_lt_top.ne).comp
      (tendsto_measure_cthickening_of_isCompact comp))
  apply ge_of_tendsto (shr.const_mul C)
  filter_upwards [self_mem_nhdsWithin] with ε he
  apply le_of_tendsto (lim.norm.pow 2)
  filter_upwards [osc, ellipse_bound hf (show 0 < ε from he),self_mem_nhdsWithin] with r h b hr
  change 0 < r at hr
  have e : dist (x + r • v) x ≤ r := by
    rw [add_comm,dist_add_self_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one]
  have le := (h _ e).trans (mul_le_mul_of_nonneg_left b hC.le)
  rw [dist_eq_norm] at le
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),mul_pow,inv_pow,
    inv_mul_le_iff₀ (sq_pos_of_pos hr)]
  exact le.trans_eq (by unfold T; ring)

private theorem coeff_energy (L : ℂ →L[ℝ] ℂ) :
    ‖dz L‖ ^ 2 + ‖dbar L‖ ^ 2 = (‖L 1‖ ^ 2 + ‖L I‖ ^ 2) / 2 := by
  simp only [← normSq_eq_norm_sq]
  simp [dz, dbar, normSq_apply]
  ring

private theorem coeff_bound {L : ℂ →L[ℝ] ℂ} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ v : ℂ, ‖v‖ = 1 → ‖L v‖ ^ 2 ≤ A * jac L) :
    ‖dbar L‖ ≤ Real.sqrt (A / (A+1)) * ‖dz L‖ := by
  have b : ‖dbar L‖ ^ 2 ≤ A * jac L := by
    linarith [h 1 norm_one,h I norm_I,coeff_energy L,sq_nonneg ‖dz L‖]
  rw [jac_eq] at b
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

/-- Ring distortion gives a uniform analytic dilatation bound wherever
the real differential exists and its Jacobian is nonnegative. -/
theorem linear_energy :
    ∃ M : ℝ, ∀ {K : ℝ}, 1 ≤ K → ∀ {D : Set ℂ} {f : ℂ → ℂ}, RingOn K D f → IsOpen D →
      ContinuousOn f D → InjOn f D → ∀ x ∈ D, DifferentiableAt ℝ f x →
      0 ≤ jac (fderiv ℝ f x) → ‖dz (fderiv ℝ f x)‖^2 + ‖dbar (fderiv ℝ f x)‖^2 ≤
        M * K * jac (fderiv ℝ f x) := by
  let m := Real.log 2 / (2*Real.pi)
  refine ⟨16 / m * volume.real (closedBall (0:ℂ) 4),?_⟩
  intro K k1
  let C := 16 / (m / K)
  have hC : 0 < C := (linear_oscillation k1).1
  let A := C * volume.real (closedBall (0:ℂ) 4)
  intro D f q op cf inj x hx hf hj
  let L := fderiv ℝ f x
  have det : volume.real (L '' closedBall 0 4) = jac L * volume.real (closedBall (0:ℂ) 4) := by
    rw [measureReal_def,Measure.addHaar_image_continuousLinearMap,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    change |L.det| * _ = _
    rw [det_jac,abs_of_nonneg hj]
    rfl
  have osc : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y : ℂ, dist y x ≤ r →
      dist (f y) (f x)^2 ≤ C * volume.real (f '' ball x (4*r)) := by
    obtain ⟨δ,hδ,inc⟩ := Metric.isOpen_iff.mp op x hx
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < δ/4 by positivity))] with r hr small
    change r < δ/4 at small
    intro y
    apply (linear_oscillation k1).2 q op cf inj x y r hr
    intro z hz
    apply inc
    rw [mem_ball]
    linarith [mem_closedBall.mp hz]
  have aux : ∀ v : ℂ, ‖v‖ = 1 → ‖L v‖ ^ 2 ≤ A * jac L := by
    intro v hv
    refine (deriv_area hC hf.hasFDerivAt osc hv).trans_eq ?_
    change C * volume.real (L '' closedBall 0 4) = A * jac L
    rw [det]
    unfold A
    ring
  
  have eq : 16 / m * volume.real (closedBall (0:ℂ) 4) * K = A := by
    unfold A C
    rw [div_div_eq_mul_div 16 m K]
    ring
  rw [eq,coeff_energy]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
    change ‖L 1‖^2 + ‖L I‖^2 ≤ A * jac L * 2
    linarith [aux 1 norm_one,aux I norm_I])

theorem uniform_dilatation {K : ℝ} (k1 : 1 ≤ K) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ {D : Set ℂ} {f : ℂ → ℂ}, RingOn K D f → IsOpen D →
      ContinuousOn f D → InjOn f D → ∀ x ∈ D, DifferentiableAt ℝ f x →
      0 ≤ jac (fderiv ℝ f x) → ‖dbar (fderiv ℝ f x)‖ ≤ k * ‖dz (fderiv ℝ f x)‖ := by
  obtain ⟨C,hC,h⟩ := uniform_oscillation k1
  let A : ℝ := C * volume.real (closedBall (0:ℂ) 4)
  have ha : 0 ≤ A := mul_nonneg hC.le measureReal_nonneg
  refine ⟨Real.sqrt (A / (A+1)),Real.sqrt_nonneg _,?_,?_⟩
  · rw [Real.sqrt_lt (by positivity) zero_le_one,one_pow,div_lt_iff₀ (by positivity)]
    linarith
  intro D f q op cf inj x hx hf hj
  let L := fderiv ℝ f x
  have det : volume.real (L '' closedBall 0 4) = jac L * volume.real (closedBall (0:ℂ) 4) := by
    rw [measureReal_def,Measure.addHaar_image_continuousLinearMap,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    change |L.det| * _ = _
    rw [det_jac,abs_of_nonneg hj]
    rfl
  have osc : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y : ℂ, dist y x ≤ r →
      dist (f y) (f x)^2 ≤ C * volume.real (f '' ball x (4*r)) := by
    obtain ⟨δ,hδ,inc⟩ := Metric.isOpen_iff.mp op x hx
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < δ/4 by positivity))] with r hr small
    change r < δ/4 at small
    intro y
    apply h q op cf inj x y r hr
    intro z hz
    apply inc
    rw [mem_ball]
    linarith [mem_closedBall.mp hz]
  apply coeff_bound ha
  intro v hv
  refine (deriv_area hC hf.hasFDerivAt osc hv).trans_eq ?_
  change C * volume.real (L '' closedBall 0 4) = A * jac L
  rw [det]
  unfold A
  ring

theorem RingOn.dilatation {D : Set ℂ} {K : ℝ} {f : ℂ → ℂ}
    (q : RingOn K D f) (op : IsOpen D) (cf : ContinuousOn f D) (inj : InjOn f D) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x ∈ D, DifferentiableAt ℝ f x →
      0 ≤ jac (fderiv ℝ f x) → ‖dbar (fderiv ℝ f x)‖ ≤ k * ‖dz (fderiv ℝ f x)‖ := by
  obtain ⟨k,hk,lt,h⟩ := uniform_dilatation q.1
  exact ⟨k,hk,lt,h q op cf inj⟩

end Quasiconformal.Rings
end
