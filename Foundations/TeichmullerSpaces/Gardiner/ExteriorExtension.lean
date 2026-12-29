/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothIsotopyExtension
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

@[expose] public section
/-! # Smooth extension to the exterior of a disk

Rescale a univalent map about the disk center. The divided difference
makes the resulting family continuous at scale zero, and the spatial
derivative there is precisely the derivative at the center.
-/
open Set Filter Topology Metric
open scoped unitInterval ContDiff
noncomputable section
namespace Teichmuller.Gardiner
namespace Exterior

private def affine (a b c : ℂ) (hc : c ≠ 0) : ℂ ≃ₜ ℂ :=
  ((Homeomorph.subRight a).trans (Homeomorph.mulRight₀ c hc)).trans (Homeomorph.addRight b)

private def centerScale (z : ℂ) (t : I) (w : ℂ) : ℂ := (w-z) * (t.val : ℂ) + z

private theorem scale_continuous (z : ℂ) :
    Continuous (fun p : I × ℂ => centerScale z p.1 p.2) := by
  unfold centerScale
  fun_prop

private theorem scale_mem {z w : ℂ} {R : ℝ} (t : I) (hw : w ∈ closedBall z R) :
    centerScale z t w ∈ closedBall z R := by
  rw [mem_closedBall,dist_eq_norm,centerScale,add_sub_cancel_right,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_right (norm_nonneg _) t.property.2).trans
    (by simpa only [mem_closedBall,dist_eq_norm] using hw)

variable (h : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} (dn : deriv h z ≠ 0)

private def family (t : I) : OpenPartialHomeomorph ℂ ℂ :=
  if ht : (t.val : ℂ) = 0 then (affine z (h z) (deriv h z) dn).toOpenPartialHomeomorph
  else ((affine z z t.val ht).toOpenPartialHomeomorph.trans h).trans
    (affine (h z) (h z) (t.val : ℂ)⁻¹ (inv_ne_zero ht)).toOpenPartialHomeomorph

private theorem family_zero :
    family h dn 0 = (affine z (h z) (deriv h z) dn).toOpenPartialHomeomorph := by
  simp [family]

private theorem family_one (w : ℂ) : family h dn 1 w = h w := by
  rw [family,dite_eq_right (by simp)]
  change (h ((w-z) * ((1 : I).val : ℂ) + z) - h z) * ((1 : I).val : ℂ)⁻¹ + h z = h w
  simp

private theorem family_source (t : I) (w : ℂ) (hw : centerScale z t w ∈ h.source) :
    w ∈ (family h dn t).source := by
  rw [family]
  split
  · exact mem_univ _
  · exact ⟨⟨trivial,hw⟩,trivial⟩

/-- The same divided-difference formula works at the center and at time zero. -/
private theorem family_value (t : I) (w : ℂ) :
    family h dn t w = (w-z) * dslope h z (centerScale z t w) + h z := by
  rw [family]
  split_ifs with ht
  · change (w-z) * deriv h z + h z = _
    simp [centerScale,ht]
  · change (h (centerScale z t w) - h z) * (t.val : ℂ)⁻¹ + h z = _
    rw [← sub_smul_dslope,smul_eq_mul]
    unfold centerScale
    rw [add_sub_cancel_right]
    field_simp

private theorem family_analytic (t : I) (w : ℂ) (hw : AnalyticAt ℂ h (centerScale z t w)) :
    AnalyticAt ℂ (family h dn t) w := by
  have sc : AnalyticAt ℂ (centerScale z t) w :=
    (((analyticAt_id.sub analyticAt_const).mul analyticAt_const).add analyticAt_const)
  rw [show ⇑(family h dn t) = fun x => (x-z) * dslope h z (centerScale z t x) + h z from
    funext (family_value h dn t)]
  exact ((analyticAt_id.sub analyticAt_const).mul ((hw.dslope z).comp sc)).add analyticAt_const

private theorem family_derivative (t : I) (w : ℂ)
    (hw : AnalyticAt ℂ h (centerScale z t w)) :
    fderiv ℝ (family h dn t) w = fderiv ℝ h (centerScale z t w) := by
  have d : HasDerivAt (family h dn t) (deriv h (centerScale z t w)) w := by
    rw [family]
    split_ifs with ht
    · have eq : centerScale z t w = z := by simp [centerScale,ht]
      rw [eq]
      change HasDerivAt (fun y => (y-z) * deriv h z + h z) (deriv h z) w
      simpa only [one_mul] using
        ((((hasDerivAt_id' w).sub_const z).mul_const (deriv h z)).add_const (h z))
    · have ds : HasDerivAt (centerScale z t) (t.val : ℂ) w := by
        simpa only [one_mul,centerScale] using!
          ((((hasDerivAt_id' w).sub_const z).mul_const (t.val : ℂ)).add_const z)
      have dh := hw.differentiableAt.hasDerivAt.comp w ds
      have dg := ((dh.sub_const (h z)).mul_const (t.val : ℂ)⁻¹).add_const (h z)
      rw [mul_assoc,mul_inv_cancel₀ ht,mul_one] at dg
      exact dg
  rw [(d.hasFDerivAt.restrictScalars ℝ).fderiv,
    (hw.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]

private theorem family_continuous {R : ℝ} (an : AnalyticOnNhd ℂ h (closedBall z R)) :
    ContinuousOn (fun p : I × ℂ => family h dn p.1 p.2) (univ ×ˢ closedBall z R) := by
  have sc : ContinuousOn (fun p : I × ℂ => dslope h z (centerScale z p.1 p.2))
      (univ ×ˢ closedBall z R) := (an.dslope z).continuousOn.comp
    (scale_continuous z).continuousOn (fun p hp => scale_mem p.1 hp.2)
  exact (((continuous_snd.sub continuous_const).continuousOn.mul sc).add
    continuousOn_const).congr (fun p _ => family_value h dn p.1 p.2)

private theorem derivative_continuous {R : ℝ} (an : AnalyticOnNhd ℂ h (closedBall z R)) :
    ContinuousOn (fun p : I × ℂ => fderiv ℝ (family h dn p.1) p.2)
      (univ ×ˢ closedBall z R) := by
  have dc : ContinuousOn (fderiv ℝ h) (closedBall z R) :=
    fun x hx => (((an x hx).contDiffAt (n := 1)).restrict_scalars ℝ
      |>.continuousAt_fderiv one_ne_zero).continuousWithinAt
  exact (dc.comp (scale_continuous z).continuousOn
    (show MapsTo (fun p : I × ℂ => centerScale z p.1 p.2) (univ ×ˢ closedBall z R)
      (closedBall z R) from fun p hp => scale_mem p.1 hp.2)).congr fun p hp =>
        family_derivative h dn p.1 p.2 (an _ (scale_mem p.1 hp.2))

end Exterior
open Exterior

/-- A holomorphic embedding near a closed disk extends to a positive C¹
diffeomorphism of the plane. Off a compact set the extension is the
affine tangent map at the center. -/
theorem exterior_extension (h : OpenPartialHomeomorph ℂ ℂ) {z : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (sub : closedBall z r ⊆ h.source)
    (an : AnalyticOnNhd ℂ h (closedBall z r)) :
    ∃ D : ℂ ≃ₜ ℂ, (∀ w, ChartPositive D w) ∧
      (∀ w ∈ closedBall z r, ⇑D =ᶠ[𝓝 w] h) ∧
      ∃ K : Set ℂ, IsCompact K ∧ ∀ w ∉ K, D w = (w-z) * deriv h z + h z := by
  have cp := isCompact_closedBall z r
  obtain ⟨δ,dp,inc⟩ := cp.exists_cthickening_subset_open
    (h.open_source.inter (isOpen_analyticAt ℂ h)) (fun x hx => ⟨sub hx,an x hx⟩)
  rw [cthickening_closedBall dp.le hr] at inc
  let R := δ + r
  have lt : r < R := lt_add_of_pos_left _ dp
  have ext : AnalyticOnNhd ℂ h (closedBall z R) := fun _ hx => (inc hx).2
  have cz : z ∈ closedBall z r := mem_closedBall_self hr
  have dn := Surface.SphereQuadratic.derivative_of_injective (an z cz)
    (h.open_source.mem_nhds (sub cz)) h.injOn
  let A := affine z (h z) (deriv h z) dn
  let E := family h dn
  let W := (fun p : I × ℂ => E p.1 p.2) '' (univ ×ˢ closedBall z R)
  have cw : IsCompact W := (isCompact_univ.prod (isCompact_closedBall z R)).image_of_continuousOn
    (family_continuous h dn ext)
  have src (t : I) : ball z R ⊆ (E t).source := fun w hw =>
    family_source h dn t w (inc (scale_mem t (ball_subset_closedBall hw))).1
  have targ (t : I) : MapsTo (E t) (ball z R) W :=
    fun w hw => ⟨(t,w),⟨mem_univ _,ball_subset_closedBall hw⟩,rfl⟩
  have pos (t : I) (w : ℂ) (hw : w ∈ ball z R) : ChartPositive (E t) w :=
    ChartPositive.of_analytic (family_analytic h dn t w
      (ext _ (scale_mem t (ball_subset_closedBall hw))))
      ((E t).open_source.mem_nhds (src t hw)) (E t).injOn
  have incl : (univ : Set I) ×ˢ ball z R ⊆ univ ×ˢ closedBall z R :=
    fun _ hx => ⟨hx.1,ball_subset_closedBall hx.2⟩
  obtain ⟨g,good,off,match'⟩ := smooth_isotopy_extension E isOpen_ball cp
    (closedBall_subset_ball lt) src targ pos ((family_continuous h dn ext).mono incl)
    ((derivative_continuous h dn ext).mono incl)
  refine ⟨A.trans g,fun w => ?_,fun w hw => ?_,A.symm '' W,cw.image A.symm.continuous,
    fun w hw => ?_⟩
  · have aa : AnalyticAt ℂ A w :=
      (((analyticAt_id.sub analyticAt_const).mul analyticAt_const).add analyticAt_const)
    exact (good (A w)).comp (ChartPositive.of_analytic aa univ_mem A.injective.injOn)
  · have eq := match' w hw
    unfold E at eq
    rw [family_zero] at eq
    filter_upwards [eq] with y hy
    exact hy.trans (family_one h dn y)
  · exact off (A w) (fun m => hw ⟨A w,m,A.symm_apply_apply w⟩)

/-- In the normalized case the exterior formula has no translation.
Conjugating by reciprocal coordinates therefore gives a regular germ
at the origin with nonzero complex derivative. -/
theorem exterior_extension_unit (h : OpenPartialHomeomorph ℂ ℂ) (fix : h 0 = 0)
    (sub : closedBall (0:ℂ) 1 ⊆ h.source)
    (an : AnalyticOnNhd ℂ h (closedBall (0:ℂ) 1)) :
    ∃ (D : ℂ ≃ₜ ℂ) (a : ℂ), a ≠ 0 ∧ (∀ w, ChartPositive D w) ∧
      (∀ w ∈ closedBall (0:ℂ) 1, ⇑D =ᶠ[𝓝 w] h) ∧
      ∃ K : Set ℂ, IsCompact K ∧ ∀ w ∉ K, D w = w * a := by
  obtain ⟨D,pos,eq,K,cp,off⟩ := exterior_extension h zero_le_one sub an
  have cz : (0 : ℂ) ∈ closedBall (0:ℂ) 1 := mem_closedBall_self zero_le_one
  have dn := Surface.SphereQuadratic.derivative_of_injective (an 0 cz)
    (h.open_source.mem_nhds (sub cz)) h.injOn
  exact ⟨D,deriv h 0,dn,pos,eq,K,cp,fun w hw => by simpa [fix] using off w hw⟩

end Teichmuller.Gardiner
end
