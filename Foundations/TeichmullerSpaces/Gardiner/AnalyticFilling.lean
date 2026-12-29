/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.AnalyticSewing
public import Foundations.TeichmullerSpaces.Gardiner.ExteriorExtension
public import Foundations.TeichmullerSpaces.Gardiner.CollarFilling

@[expose] public section

/-! # Filling a circle with holomorphic boundary germs

Uniformization separates the map into an inside and an outside univalent
coordinate. Extend the outside coordinate in the reciprocal chart, where it
fixes zero. Its affine behavior at infinity gives a positive C¹ map at the
center after converting back to the original chart.
-/

open Set Function Filter Topology Metric Bornology
noncomputable section
namespace Teichmuller.Gardiner

private theorem reciprocal_continuous (H : ℂ ≃ₜ ℂ) (hz : H 0 = 0) :
    Continuous (fun w : ℂ => (H (w⁻¹))⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases hw : w = 0
  · subst w
    rw [continuousAt_iff_punctured_nhds,inv_zero,hz,inv_zero]
    have t : Tendsto H (cobounded ℂ) (cobounded ℂ) := by
      rw [Metric.cobounded_eq_cocompact]
      exact H.isClosedEmbedding.tendsto_cocompact
    exact tendsto_inv₀_cobounded.comp (t.comp tendsto_inv₀_nhdsNE_zero)
  · have ne : H (w⁻¹) ≠ 0 := fun he => inv_ne_zero hw (H.injective (he.trans hz.symm))
    exact (H.continuous.continuousAt.comp (f := Inv.inv) (continuousAt_id.inv₀ hw)).inv₀ ne

private def reciprocal_homeomorph (H : ℂ ≃ₜ ℂ) (hz : H 0 = 0) : ℂ ≃ₜ ℂ where
  toFun w := (H (w⁻¹))⁻¹
  invFun w := (H.symm (w⁻¹))⁻¹
  left_inv := fun w => by simp
  right_inv := fun w => by simp
  continuous_toFun := reciprocal_continuous H hz
  continuous_invFun := reciprocal_continuous H.symm (H.symm_apply_eq.mpr hz.symm)

private theorem chartPositive_inv {w : ℂ} (ne : w ≠ 0) : ChartPositive Inv.inv w :=
  ChartPositive.of_analytic (analyticAt_id.inv ne) univ_mem inv_injective.injOn

private theorem positive_reciprocal (D : ℂ ≃ₜ ℂ) (zero : D 0 = 0)
    (pos : ∀ w, ChartPositive D w) {a : ℂ} (ne : a ≠ 0) {K : Set ℂ} (cp : IsCompact K)
    (off : ∀ w ∉ K, D w = w * a) (w : ℂ) :
    ChartPositive (reciprocal_homeomorph D zero) w := by
  by_cases hw : w = 0
  · subst w
    have p : ChartPositive (fun y : ℂ => y * a⁻¹) 0 :=
      ChartPositive.of_analytic (analyticAt_id.mul analyticAt_const) univ_mem
        (fun _ _ _ _ h => mul_right_cancel₀ (inv_ne_zero ne) h)
    apply p.congr
    have far : ∀ᶠ y in 𝓝[≠] (0:ℂ), y⁻¹ ∉ K := tendsto_inv₀_nhdsNE_zero.eventually
      (show ∀ᶠ y in cobounded ℂ, y ∉ K from cp.isBounded)
    filter_upwards [eventually_nhdsWithin_iff.mp far] with y hy
    change (D (y⁻¹))⁻¹ = y * a⁻¹
    by_cases h : y = 0
    · simp [h,zero]
    · rw [off _ (hy h),mul_inv,inv_inv]
  · have nz : D (w⁻¹) ≠ 0 := fun eq => inv_ne_zero hw (D.injective (eq.trans zero.symm))
    exact ChartPositive.comp (f := D ∘ Inv.inv) (g := Inv.inv)
      (chartPositive_inv nz) ((pos (w⁻¹)).comp (chartPositive_inv hw))

/-- Extend the exterior by passing to the unit disk in reciprocal
coordinates. Agreement holds on a neighborhood of every exterior point,
including the boundary. -/
theorem smooth_exterior_coordinate (H : ℂ ≃ₜ ℂ) (hz : H 0 = 0)
    (an : AnalyticOnNhd ℂ (fun w : ℂ => (H (w⁻¹))⁻¹) (closedBall 0 1)) :
    ∃ J : ℂ ≃ₜ ℂ, J 0 = 0 ∧ (∀ x, ChartPositive J x) ∧
      ∀ x ∉ ball (0:ℂ) 1, J =ᶠ[𝓝 x] H := by
  let B := reciprocal_homeomorph H hz
  have b0 : B 0 = 0 := by change (H 0⁻¹)⁻¹ = 0; rw [inv_zero,hz,inv_zero]
  obtain ⟨D,a,ne,pos,eq,K,cp,off⟩ :=
    exterior_extension_unit B.toOpenPartialHomeomorph b0 (subset_univ _) an
  have d0 : D 0 = 0 := (eq 0 (mem_closedBall_self zero_le_one)).self_of_nhds.trans b0
  let J := reciprocal_homeomorph D d0
  have j0 : J 0 = 0 := by change (D 0⁻¹)⁻¹ = 0; rw [inv_zero,d0,inv_zero]
  refine ⟨J,j0,positive_reciprocal D d0 pos ne cp off,fun x hx => ?_⟩
  have norm : 1 ≤ ‖x‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr hx)
  have nx : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le norm)
  have xi : x⁻¹ ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff,norm_inv]
    exact inv_le_one_of_one_le₀ norm
  have cont : ContinuousAt Inv.inv x := continuousAt_id.inv₀ nx
  filter_upwards [cont.eventually (eq _ xi)] with w hw
  change D (w⁻¹) = (H (w⁻¹)⁻¹)⁻¹ at hw
  change (D (w⁻¹))⁻¹ = H w
  rw [hw,inv_inv,inv_inv]

private theorem positive_inside_inverse (e : OpenPartialHomeomorph ℂ ℂ)
    (sub : closedBall (0:ℂ) 1 ⊆ e.source) (H : ℂ ≃ₜ ℂ)
    (an : AnalyticOnNhd ℂ (H ∘ e.symm) (e '' closedBall 0 1)) {y : ℂ}
    (hy : y ∈ closedBall (0:ℂ) 1) : ChartPositive (e ∘ H.symm) (H y) := by
  have ey := e.map_source (sub hy)
  have cp : ChartPositive (H ∘ e.symm) (e y) :=
    ChartPositive.of_analytic (an _ (mem_image_of_mem _ hy)) (e.open_target.mem_nhds ey)
      (fun _ hu _ hv h => e.symm.injOn hu hv (H.injective h))
  have left : ∀ᶠ w in 𝓝 (e y), (e ∘ H.symm) ((H ∘ e.symm) w) = w := by
    filter_upwards [e.open_target.eventually_mem ey] with w hw
    rw [comp_apply,comp_apply,H.symm_apply_apply,e.right_inv hw]
  have inv := ChartPositive.localInverse (g := e ∘ H.symm) cp left
  rwa [comp_apply,e.left_inv (sub hy)] at inv

/-- The correction fixes the center and has the identity germ at every
point outside the open unit disk, including all boundary points. -/
theorem analytic_filling_centered (e : OpenPartialHomeomorph ℂ ℂ)
    (sub : closedBall (0:ℂ) 1 ⊆ e.source)
    (an : ∀ w ∈ sphere (0:ℂ) 1, AnalyticAt ℂ e w) :
    ∃ f : ℂ ≃ₜ ℂ, f 0 = 0 ∧ (∀ x ∉ ball (0:ℂ) 1, f =ᶠ[𝓝 x] id) ∧
      ∀ x ∈ closedBall (0:ℂ) 1, ChartPositive (e ∘ f) x := by
  obtain ⟨H,hz,inside,outside⟩ := analytic_sewing e sub an
  obtain ⟨J,jz,pos,eq⟩ := smooth_exterior_coordinate H hz outside
  let f := J.trans H.symm
  have zero : f 0 = 0 := H.symm_apply_eq.mpr (jz.trans hz.symm)
  have off (x : ℂ) (hx : x ∉ ball (0:ℂ) 1) : f =ᶠ[𝓝 x] id := by
    filter_upwards [eq x hx] with w hw
    exact H.symm_apply_eq.mpr hw
  refine ⟨f,zero,off,fun x hx => ?_⟩
  have fx : f x ∈ closedBall (0:ℂ) 1 := by
    by_contra m
    have ff : f (f x) = f x := (off (f x) (fun h => m (ball_subset_closedBall h))).self_of_nhds
    exact m (by rw [f.injective ff]; exact hx)
  have good := positive_inside_inverse e sub H inside fx
  change ChartPositive (e ∘ H.symm) (H (H.symm (J x))) at good
  rw [H.apply_symm_apply] at good
  exact good.comp (pos x)

/-- A homeomorphism holomorphic on a collar of the unit circle admits
a positive C¹ filling by a correction supported inside the disk. -/
theorem analytic_filling (e : OpenPartialHomeomorph ℂ ℂ)
    (sub : closedBall (0:ℂ) 1 ⊆ e.source)
    (an : ∀ w ∈ sphere (0:ℂ) 1, AnalyticAt ℂ e w) :
    ∃ f : ℂ ≃ₜ ℂ, (∀ x ∉ ball (0:ℂ) 1, f x = x) ∧
      (∀ x ∈ sphere (0:ℂ) 1, f =ᶠ[𝓝 x] id) ∧
      ∀ x ∈ closedBall (0:ℂ) 1, ChartPositive (e ∘ f) x := by
  obtain ⟨f,_,off,good⟩ := analytic_filling_centered e sub an
  exact ⟨f,fun x hx => (off x hx).self_of_nhds,
    fun x hx => off x (fun h => (mem_ball.mp h).ne (mem_sphere.mp hx)),good⟩

end Teichmuller.Gardiner
end
