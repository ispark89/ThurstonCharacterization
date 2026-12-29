/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothingPatches

@[expose] public section

/-! # Smoothing on a prescribed concentric disk

Extend the translated germ at the center and use its inverse as a correction.
A compactly supported positive C¹ contraction sends the prescribed core into
the neighborhood where the corrected map is already a translation.
-/

open Set Filter Topology Metric Thurston
open scoped NNReal
noncomputable section
namespace Teichmuller.Gardiner

/-- Small real multiples of a compactly supported C¹ displacement give
positive C¹ homeomorphisms when added to the identity. -/
theorem small_c1_displacement {d : ℂ → ℂ} (cp : HasCompactSupport d)
    (cd : ContDiff ℝ 1 d) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ h : ℂ ≃ₜ ℂ,
      (∀ w, h w = w + t • d w) ∧ ∀ w, ChartPositive h w := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cp cd one_ne_zero
  let E := ContinuousLinearMap.id ℝ ℂ
  have ide : 0 < E.det := by
    simpa only [fderiv_id] using (chartPositive_iff.mp (chartPositive_id 0)).2
  have near : ∀ᶠ L : ℂ →L[ℝ] ℂ in 𝓝 E, 0 < L.det :=
    ContinuousLinearMap.continuous_det.continuousAt.eventually (lt_mem_nhds ide)
  obtain ⟨ε,hε,det⟩ := Metric.eventually_nhds_iff.mp near
  have small : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ * K < min ε 1 :=
    (continuous_norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simp [hε]))
  filter_upwards [small] with t ht
  let g : ℂ → ℂ := fun w => t • d w
  let k : ℝ≥0 := ‖t‖₊ * K
  have hl : LipschitzWith k g := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist (t • d p) (t • d q) ≤ ‖t‖ * (K : ℝ) * dist p q
    rw [dist_smul₀,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK.dist_le_mul _ _) (norm_nonneg _)
  let f : ℂ → ℂ := id + g
  let e := ContinuousLinearEquiv.refl ℝ ℂ
  have ha : ApproximatesLinearOn f (e : ℂ →L[ℝ] ℂ) univ k := by
    apply LipschitzOnWith.approximatesLinearOn
    have he : f - ⇑(e : ℂ →L[ℝ] ℂ) = g := by
      funext w
      change w + g w - w = g w
      abel
    rw [he]
    exact hl.lipschitzOnWith
  have hk : k < ‖(e.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    change k < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id,inv_one,← NNReal.coe_lt_coe,NNReal.coe_one]
    exact (lt_min_iff.mp ht).2
  refine ⟨ha.toHomeomorph f (.inr hk),fun w => rfl,fun w => chartPositive_iff.mpr ?_⟩
  have cg : ContDiff ℝ 1 g := (contDiff_const (c := t)).smul cd
  refine ⟨(contDiff_id.add cg).contDiffAt,?_⟩
  change 0 < (fderiv ℝ (id + g) w).det
  rw [fderiv_add differentiableAt_id (cg.differentiable one_ne_zero w),fderiv_id]
  apply det
  rw [add_comm,dist_add_self_left]
  exact (norm_fderiv_le_of_lipschitz ℝ hl).trans_lt (lt_min_iff.mp ht).1

private theorem contract_disk_step (z : ℂ) {r s : ℝ} (hs : 0 < s) (lt : s < r) :
    ∃ (g : ℂ ≃ₜ ℂ) (q : ℝ), 0 < q ∧ q < 1 ∧
      (∀ w ∉ closedBall z r, g w = w) ∧ (∀ w, ChartPositive g w) ∧
      ∀ w ∈ closedBall z s, dist (g w) z = q * dist w z := by
  let b : ContDiffBump z := ⟨s,r,hs,lt⟩
  let d : ℂ → ℂ := fun w => b w • (z - w)
  have cd : ContDiff ℝ 1 d := b.contDiff.smul (contDiff_const.sub contDiff_id)
  have cp : HasCompactSupport d :=
    b.hasCompactSupport.smul_right (f' := fun w => z - w)
  obtain ⟨t,⟨g,eg,pg⟩,tp,tl⟩ := ((small_c1_displacement cp cd).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) |>.and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  refine ⟨g,1-t,sub_pos.mpr tl,sub_lt_self _ tp,?_,pg,?_⟩
  · intro w hw
    rw [eg]
    simp only [d,b.zero_of_le_dist (le_of_not_ge (mt mem_closedBall.mpr hw)),
      zero_smul,smul_zero,add_zero]
  · intro w hw
    have e : g w - z = (1 - t) • (w - z) := by
      rw [eg]
      simp only [d,b.one_of_mem_closedBall hw,one_smul,sub_smul,smul_sub]
      abel
    rw [dist_eq_norm,e,norm_smul,Real.norm_of_nonneg (sub_pos.mpr tl).le,dist_eq_norm]

/-- An ambient positive C¹ diffeomorphism, fixed off the outer disk,
can compress the inner disk into any neighborhood of its center. -/
theorem compress_disk (z : ℂ) {r s : ℝ} (hs : 0 < s) (lt : s < r) {U : Set ℂ} (hu : U ∈ 𝓝 z) :
    ∃ g : ℂ ≃ₜ ℂ, g z = z ∧ (∀ w ∉ closedBall z r, g w = w) ∧
      (∀ w, ChartPositive g w) ∧ MapsTo g (closedBall z s) U := by
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨g,q,qp,ql,off,pos,contract⟩ := contract_disk_step z hs lt
  have it (n : ℕ) : ∃ h : ℂ ≃ₜ ℂ, (∀ w ∉ closedBall z r, h w = w) ∧
      (∀ w, ChartPositive h w) ∧
      ∀ w ∈ closedBall z s, dist (h w) z = q ^ n * dist w z := by
    induction n with
    | zero =>
      exact ⟨Homeomorph.refl ℂ,fun _ _ => rfl,chartPositive_id,by simp⟩
    | succ n ih =>
      obtain ⟨h,ho,hp,hd⟩ := ih
      refine ⟨h.trans g,fun w hw => ?_,fun w => (pos (h w)).comp (hp w),?_⟩
      · rw [Homeomorph.trans_apply,ho w hw,off w hw]
      · intro w hw
        have inside : h w ∈ closedBall z s := by
          rw [mem_closedBall,hd w hw]
          exact (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ qp.le ql.le)).trans
            (mem_closedBall.mp hw)
        rw [Homeomorph.trans_apply,contract _ inside,hd w hw,pow_succ',mul_assoc]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos ep hs) ql
  obtain ⟨h,ho,hp,hd⟩ := it n
  have center : h z = z := dist_eq_zero.mp (by
    rw [hd z (mem_closedBall_self hs.le),dist_self,mul_zero])
  refine ⟨h,center,ho,hp,fun w hw => sub ?_⟩
  rw [mem_ball,hd w hw]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) (pow_nonneg qp.le n)).trans_lt
    ((lt_div_iff₀ hs).mp hn)

theorem compress_disk_core (z : ℂ) {r : ℝ} (hr : 0 < r) {U : Set ℂ} (hu : U ∈ 𝓝 z) :
    ∃ g : ℂ ≃ₜ ℂ, g z = z ∧ (∀ w ∉ closedBall z r, g w = w) ∧
      (∀ w, ChartPositive g w) ∧ MapsTo g (closedBall z (r/2)) U :=
  compress_disk z (half_pos hr) (half_lt_self hr) hu

/-- Cancel the nonlinear part of an oriented germ on a neighborhood,
without moving the center or any point outside the prescribed ball. -/
theorem straighten_center (e : OpenPartialHomeomorph ℂ ℂ) {z : ℂ}
    (hz : z ∈ e.source) (pos : SameOrientation z id e) {r : ℝ} (hr : 0 < r) :
    ∃ g : ℂ ≃ₜ ℂ, g z = z ∧ (∀ w ∉ closedBall z r, g w = w) ∧
      (e ∘ g) =ᶠ[𝓝 z] (fun w => w + (e z - z)) := by
  let t := e z - z
  let a := e.trans (Homeomorph.addRight (-t)).toOpenPartialHomeomorph
  have az : z ∈ a.source := ⟨hz,trivial⟩
  have fix : a z = z := by
    change e z + -(e z - z) = z
    abel
  have same : SameOrientation z id a := by
    obtain ⟨L,hL⟩ := pos
    refine ⟨L,?_⟩
    filter_upwards [hL] with w hw
    refine ⟨hw.1,?_⟩
    change e w + -t - (e z + -t) = _
    rw [add_sub_add_right_eq_sub,hw.2]
  obtain ⟨h,K,_,sub,off,eq⟩ := extend_positive_germ a az fix same isOpen_ball (mem_ball_self hr)
  have center : h.symm z = z := h.symm_apply_eq.mpr (eq.self_of_nhds.trans fix).symm
  refine ⟨h.symm,center,fun w hw =>
    h.symm_apply_eq.mpr (off _ (fun k => hw (ball_subset_closedBall (sub k)))).symm,?_⟩
  have tend : Tendsto h.symm (𝓝 z) (𝓝 z) := by
    simpa only [center] using (h.symm.continuous.continuousAt (x := z)).tendsto
  filter_upwards [tend.eventually eq] with w hw
  rw [h.apply_symm_apply] at hw
  exact sub_eq_iff_eq_add.mp (show e (h.symm w) - t = w from hw.symm)

/-- The correction fixes the center. Positivity at the center suffices
because only its germ is used before compressing the disk. -/
theorem smooth_disk_inside (e : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} {r s : ℝ}
    (hs : 0 < s) (lt : s < r) (hz : z ∈ e.source) (pos : SameOrientation z id e) :
    ∃ f : ℂ ≃ₜ ℂ, f z = z ∧ (∀ w ∉ closedBall z r, f w = w) ∧
      ∀ w ∈ closedBall z s, ChartPositive (e ∘ f) w := by
  obtain ⟨g,gz,off,eq⟩ := straighten_center e hz pos (hs.trans lt)
  have tr : ChartPositive (fun w => w + (e z - z)) z :=
    ChartPositive.of_analytic (analyticAt_id.add analyticAt_const) univ_mem
      (fun _ _ _ _ h => add_right_cancel h)
  have near : {w | ChartPositive (e ∘ g) w} ∈ 𝓝 z := (tr.congr eq).eventually
  obtain ⟨h,hz',ho,hp,inside⟩ := compress_disk z hs lt near
  refine ⟨h.trans g,by rw [Homeomorph.trans_apply,hz',gz],fun w hw => ?_,fun w hw => ?_⟩
  · rw [Homeomorph.trans_apply,ho w hw,off w hw]
  · exact ChartPositive.comp (g := e ∘ g) (f := h) (inside hw) (hp w)

theorem smooth_disk_core_fixed (e : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ e.source) (pos : SameOrientation z id e) :
    ∃ f : ℂ ≃ₜ ℂ, f z = z ∧ (∀ w ∉ closedBall z r, f w = w) ∧
      ∀ w ∈ closedBall z (r/2), ChartPositive (e ∘ f) w :=
  smooth_disk_inside e (half_pos hr) (half_lt_self hr) hz pos

/-- Smooth a positively oriented change of charts on the prescribed
concentric half-disk by a homeomorphism supported in the original disk. -/
theorem smooth_disk_core (e : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (sub : closedBall z r ⊆ e.source) (pos : ∀ w ∈ closedBall z r, SameOrientation w id e) :
    ∃ f : ℂ ≃ₜ ℂ, (∀ w ∉ closedBall z r, f w = w) ∧
      ∀ w ∈ closedBall z (r/2), ChartPositive (e ∘ f) w := by
  have hz := mem_closedBall_self (x := z) hr.le
  obtain ⟨f,_,off,good⟩ := smooth_disk_core_fixed e hr (sub hz) (pos z hz)
  exact ⟨f,off,good⟩

end Teichmuller.Gardiner
end
