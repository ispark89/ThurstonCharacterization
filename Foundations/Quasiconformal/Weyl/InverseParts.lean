/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.InvD
public import Foundations.Quasiconformal.Weyl.WeylFactor
public import Foundations.Quasiconformal.Weyl.SobolevPlane

@[expose] public section
/-! # Weak derivative of an inverse, in source coordinates

Use the alternating product of two derivatives. The first function is
the component of the original map perpendicular to the test direction.
The other is the coordinate times the pulled-back test function.
Expanding the alternating product yields the inverse derivative multiplied
by the Jacobian, so no nonvanishing assumption is required at a point
where the full differential vanishes. -/
open Complex Set Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Surface.Weyl
open Beltrami

private def perp (a : ℂ) : ℂ →L[ℝ] ℂ :=
  ofRealCLM.comp (a.im • reCLM - a.re • imCLM)

private theorem perp_value (a u : ℂ) : perp a u = ((a.im*u.re - a.re*u.im : ℝ) : ℂ) := rfl

private theorem adjugate (L : ℂ →L[ℝ] ℂ) (zero : jac L = 0 → L = 0) (a : ℂ) :
    invD L a * (jac L : ℂ) = perp a (L 1) * I - perp a (L I) := by
  by_cases h : jac L = 0
  · rw [zero h]
    simp [jac]
  rw [invD,div_mul_cancel₀ _ (ofReal_ne_zero.mpr h),perp_value,perp_value]
  apply Complex.ext <;> simp only [sub_re,sub_im,mul_re,mul_im,conj_re,conj_im] <;>
    simp [dz,dbar] <;> ring

private theorem decompose_linear (L : ℂ →L[ℝ] ℂ) (u : ℂ) :
    L u = u.re * L 1 + u.im * L I := by
  have e : u = u.re • (1 : ℂ) + u.im • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    L u = L (u.re • (1 : ℂ) + u.im • I) := congrArg L e
    _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

private theorem perp_chain (L M : ℂ →L[ℝ] ℂ) (a : ℂ) :
    wedge ((perp a).comp L) (M.comp L) = M a * (jac L : ℂ) := by
  simp only [wedge,ContinuousLinearMap.comp_apply,decompose_linear M (L 1),
    decompose_linear M (L I),decompose_linear M a,perp_value]
  apply Complex.ext <;> simp [jac] <;> ring

variable {D : Set ℂ} {g f φ : ℂ → ℂ}

private theorem inverse_identity (a : ℂ) {z : ℂ} (dg : DifferentiableAt ℝ g z)
    (dp : DifferentiableAt ℝ φ (g z))
    (zero : jac (fderiv ℝ g z) = 0 → fderiv ℝ g z = 0) :
    wedge (fderiv ℝ (perp a ∘ g) z) (fderiv ℝ (id * (φ ∘ g)) z) =
      z * fderiv ℝ φ (g z) a * (jac (fderiv ℝ g z) : ℂ) +
      invD (fderiv ℝ g z) a * φ (g z) * (jac (fderiv ℝ g z) : ℂ) := by
  have h := perp_chain (fderiv ℝ g z) (fderiv ℝ φ (g z)) a
  have k := adjugate _ zero a
  rw [fderiv_comp z (perp a).differentiableAt dg,(perp a).fderiv,
    fderiv_mul differentiableAt_id (dp.comp z dg),fderiv_comp z dp dg]
  simp [wedge,smul_eq_mul] at h ⊢
  linear_combination z * h - φ (g z) * k

private theorem compact_product (op : IsOpen D) (hg : Admissible D g)
    {v : ℂ → ℂ} (hv : LocalL2 D v) (cv : HasCompactSupport v) (sv : tsupport v ⊆ D)
    {a : ℂ} (ha : ‖a‖ = 1) :
    Integrable (fun z => fderiv ℝ g z a * v z) (volume.restrict D) := by
  have sub : Function.support (fun z => fderiv ℝ g z a * v z) ⊆ tsupport v := by
    intro z hz
    by_contra h
    exact hz (by simp [(zero_off h).1])
  exact ((integrableOn_iff_integrable_of_support_subset sub).mp
    ((hg.memLp op cv sv ha).integrable_mul (hv _ cv sv))).integrableOn

private theorem wedge_integrable (op : IsOpen D) (hg : Admissible D g)
    {v : ℂ → ℂ} (hv : Admissible D v) (cv : HasCompactSupport v) (sv : tsupport v ⊆ D) :
    Integrable (fun z => wedge (fderiv ℝ g z) (fderiv ℝ v z)) (volume.restrict D) := by
  have piece {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      Integrable (fun z => fderiv ℝ g z a * fderiv ℝ v z b) (volume.restrict D) := by
    have sub : tsupport (fun z => fderiv ℝ v z b) ⊆ tsupport v := by
      apply closure_minimal _ (isClosed_tsupport v)
      intro z hz
      by_contra h
      exact hz (by simp [(zero_off h).2])
    exact compact_product op hg (fun _ cp inc => hv.memLp op cp inc hb)
      (cv.isCompact.of_isClosed_subset (isClosed_tsupport _) sub) (sub.trans sv) ha
  exact (piece norm_one norm_I).sub (piece norm_I norm_one)

/-- Integration by parts for the inverse in the original variables. -/
theorem inverse_parts (op : IsOpen D) (hg : Admissible D g) (inj : InjOn g D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    (zero : ∀ᵐ z : ℂ, z ∈ D → jac (fderiv ℝ g z) = 0 → fderiv ℝ g z = 0)
    (inv : LeftInvOn f g D) (φ : ℂ → ℂ) (hp : ContDiff ℝ 1 φ)
    (cp : HasCompactSupport φ) (sub : tsupport φ ⊆ g '' D) (a : ℂ) :
    (∫ z in D, (f (g z) * fderiv ℝ φ (g z) a) * (jac (fderiv ℝ g z) : ℂ)) =
      -(∫ z in D, (invD (fderiv ℝ g z) a * φ (g z)) * (jac (fderiv ℝ g z) : ℂ)) := by
  let u := perp a ∘ g
  let v := D.indicator (id * (φ ∘ g))
  let t := D.indicator (φ ∘ g)
  have hu : Admissible D u := hg.comp op (perp a).contDiff
  obtain ⟨cv,sv⟩ := compact_test op hg.1 inj og cp sub id
  have ev : EqOn v (id * (φ ∘ g)) D := fun _ hz => indicator_of_mem hz _
  have hv : Admissible D v :=
    ((Admissible.smooth op contDiff_id).mul op (hg.comp op hp)).congr op ev
  have cover : HasCompactSupport t ∧ tsupport t ⊆ D := by
    simpa only [t,Function.comp_def,one_mul] using compact_test op hg.1 inj og cp sub (fun _ => 1)
  have et : EqOn t (φ ∘ g) D := fun _ hz => indicator_of_mem hz _
  have ht : Admissible D t := (hg.comp op hp).congr op et
  let R (z : ℂ) := invD (fderiv ℝ g z) a * φ (g z) * (jac (fderiv ℝ g z) : ℂ)
  have ir : Integrable R (volume.restrict D) := by
    have bound := fun {b : ℂ} (hb : ‖b‖ = 1) =>
      compact_product op hu (ht.sobolev op).value cover.1 cover.2 hb
    apply (((bound (b := 1) norm_one).mul_const I).sub (bound norm_I)).congr
    filter_upwards [ae_restrict_mem op.measurableSet,ae_restrict_of_ae zero,ae_restrict_of_ae hg.2.1]
      with z hz z0 dz
    simp only [Pi.sub_apply,u,fderiv_comp z (perp a).differentiableAt (dz hz),(perp a).fderiv,
      ContinuousLinearMap.comp_apply,et hz,Function.comp_apply,R]
    linear_combination - φ (g z) * adjugate _ (z0 hz) a
  have iw := wedge_integrable op hu hv cv sv
  rw [← zero_sub (∫ z in D, R z),← hu.integral_wedge op hv cv sv,← integral_sub iw ir]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem op.measurableSet,ae_restrict_of_ae zero,ae_restrict_of_ae hg.2.1]
    with z hz z0 dz
  have de : fderiv ℝ v z = fderiv ℝ (id * (φ ∘ g)) z :=
    (show v =ᶠ[𝓝 z] id * (φ ∘ g) from (op.eventually_mem hz).mono fun _ h => ev h).fderiv_eq
  rw [de,inv hz,inverse_identity a (dz hz) (hp.differentiable one_ne_zero _) (z0 hz)]
  exact (add_sub_cancel_right _ _).symm

end Surface.Weyl
end
