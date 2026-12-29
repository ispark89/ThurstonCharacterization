/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.BersBound
public import Foundations.HyperbolicSurfaces.Collar.AffineDeck
@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
attribute [local instance] UniformizedSurface.topology UniformizedSurface.charted
  UniformizedSurface.hausdorff UniformizedSurface.analytic
namespace HyperbolicMotionData
open Collar Collar.Polar Collar.Holonomy Complex

theorem real_normal {A B C D : ℝ} (det : A*D-B*C = 1) :
    ∃ h, RealMobius h ∧ ∀ z ∈ halfPlane, ((C:ℂ)*z+D)*h z = (A:ℂ)*z+B := by
  by_cases c : C = 0
  · subst C
    simp at det
    have d := right_ne_zero_of_mul_eq_one det
    refine ⟨_,RealMobius.linear (A/D) (B/D) ?_,?_⟩
    · rw [show A/D = 1/D^2 by field_simp; linarith]
      positivity
    intro z _
    push_cast
    have nd : (D:ℂ) ≠ 0 := by exact_mod_cast d
    simp only [zero_mul,zero_add]
    field_simp
  refine ⟨_,RealMobius.pole (A/C) (-1 / (C : ℝ)^2) (-D / C) (by
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero c)),?_⟩
  intro z hz
  have n : (C:ℂ) ≠ 0 := by exact_mod_cast c
  have e : z - ((-D / C:ℝ):ℂ) ≠ 0 := by
    change 0 < z.im at hz
    intro h
    rw [sub_eq_zero.mp h,ofReal_im] at hz
    exact lt_irrefl _ hz
  have t : (A:ℂ)*D-B*C = 1 := by exact_mod_cast det
  rw [poleMap,← div_eq_mul_inv]
  push_cast at e ⊢
  have nd : (C:ℂ)*z+D ≠ 0 := by
    intro q
    apply e
    field_simp
    linear_combination q
  field_simp
  linear_combination t - (mul_inv_cancel₀ nd)

set_option maxHeartbeats 800000 in
theorem cay_real (m : U) (v : m.valid) :
    ∃ h, RealMobius h ∧ ∀ z ∈ halfPlane, uncay I (m.act (cay I z)) = h z := by
  have hi : 0 < I.im := by simp
  obtain ⟨h,r,e⟩ := real_normal (A := m.a.re+m.b.re) (B := m.a.im-m.b.im)
    (C := -(m.a.im+m.b.im)) (D := m.a.re-m.b.re) (by
      simp only [U.valid,normSq_apply] at v
      linarith)
  refine ⟨h,r,fun z hz => ?_⟩
  have u := inside.mpr (cay_disk hi (show 0 < z.im from hz))
  have n := U.den_ne v u
  have g := e z hz
  have nz := away_conj hi (show 0 < z.im from hz)
  rw [uncay,div_eq_iff (disk_denom (inside.mp (U.maps v u))),U.act]
  field_simp
  unfold U.den cay
  field_simp
  have a := congrArg Complex.re g
  have b := congrArg Complex.im g
  apply Complex.ext <;>
    simp only [add_re,add_im,sub_re,sub_im,mul_re,mul_im,conj_re,conj_im,
      I_re,I_im,ofReal_re,ofReal_im] at a b ⊢ <;> linarith
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}

theorem deck_transitive (H : HyperbolicMotionData M) {z w : ℂ}
    (hz : z ∈ halfPlane) (hw : w ∈ halfPlane) (eq : H.projection z = H.projection w) :
    ∃ h, RealMobius h ∧ EqOn (H.projection ∘ h) H.projection halfPlane ∧ h w = z := by
  have hi : 0 < I.im := by simp
  have hf' : MapsTo (uncay I) disk halfPlane := fun _ h => uncay_upper hi (inside.mp h)
  have hk' : MapsTo (cay I) halfPlane disk := fun _ h => inside.mpr (cay_disk hi h)
  have df' : DifferentiableOn ℂ (uncay I) disk := by
    have h : ∀ z ∈ disk, 1-z ≠ 0 := fun _ hz => disk_denom (inside.mp hz)
    unfold uncay
    fun_prop (disch := assumption)
  have dk' : DifferentiableOn ℂ (cay I) halfPlane := by
    have h : ∀ z ∈ halfPlane, z - conj I ≠ 0 := fun _ hz => away_conj hi hz
    unfold cay
    fun_prop (disch := assumption)
  let e : disk ≃ₜ ↥halfPlane := {
    toFun := fun x => ⟨uncay I x, hf' x.property⟩
    invFun := fun x => ⟨cay I x, hk' x.property⟩
    left_inv := fun x => Subtype.ext (cay_uncay hi (inside.mp x.property))
    right_inv := fun x => Subtype.ext (uncay_cay hi x.property)
    continuous_toFun := df'.continuousOn.domRestrict.subtype_mk _
    continuous_invFun := dk'.continuousOn.domRestrict.subtype_mk _ }
  let p := H.cover.proj ∘ uncay I
  have cov : IsCoveringMap (disk.domRestrict p) := H.cover.covering.comp_homeomorph e
  have hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p disk :=
    H.cover.holomorphic.comp df'.mdifferentiableOn hf'
  have same : p (cay I z) = p (cay I w) := by
    unfold p
    rw [comp_apply,comp_apply,uncay_cay hi hz,uncay_cay hi hw]
    exact H.model.mark.injective (Subtype.ext (M.f.injective eq))
  obtain ⟨m,d,t⟩ := same_fiber cov hol (hk' hz) (hk' hw) same
  obtain ⟨h,r,a⟩ := cay_real m d.1
  refine ⟨h,r,?_,by rw [← a w hw,t,uncay_cay hi hz]⟩
  intro x hx
  have u := d.2 _ (hk' hx)
  unfold p at u
  rw [comp_apply,comp_apply,a x hx,uncay_cay hi hx] at u
  exact congrArg (fun y => M.f (H.model.mark y).val) u

end HyperbolicMotionData
end Teichmuller.Gardiner
end
