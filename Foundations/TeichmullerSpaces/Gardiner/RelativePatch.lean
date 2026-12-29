/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.Existence
public import Foundations.Quasiconformal.Weyl.JacobianImage
public import TeichmullerSpace.RelTransport

@[expose] public section
open Surface Surface.Beltrami Surface.Weyl Quasiconformal.Tensor
open Set Filter Topology MeasureTheory
open scoped ComplexConjugate Manifold ContDiff
noncomputable section
namespace Quasiconformal.Tensor

/-- The Wirtinger chain rule for arbitrary real linear maps, without
any global normalization of the planar domains. -/
private theorem real_parts (A B : ℂ →L[ℝ] ℂ) :
    dz (A.comp B) = dz A * dz B + dbar A * conj (dbar B) ∧
    dbar (A.comp B) = dz A * dbar B + dbar A * conj (dz B) := by
  have lin (d : ℂ) : A d = d.re * A 1 + d.im * A Complex.I := by
    have e : d = d.re • (1 : ℂ) + d.im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    exact (congrArg A e).trans (by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul])
  simp only [dz,dbar,ContinuousLinearMap.comp_apply,lin (B 1),lin (B Complex.I)]
  constructor <;> apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im] <;> simp <;> ring

/-- Local differential estimate for the relative map. The exceptional
case of a zero base differential is handled later by the Jacobian. -/
theorem relative_linear_bound (A B : ℂ →L[ℝ] ℂ) {u v : ℂ} {r : ℝ}
    (nz : dz B ≠ 0) (su : ‖u‖ < 1) (sv : ‖v‖ < 1)
    (e : dbar B = u * dz B) (f : dbar (A.comp B) = v * dz (A.comp B))
    (bd : ‖(v-u)/(1-conj u*v)‖ ≤ r) :
    ‖dbar A‖ ≤ r * ‖dz A‖ := by
  rw [(real_parts A B).1,(real_parts A B).2,e,map_mul] at f
  have a : dbar A * (1-v*conj u) * conj (dz B) = (v-u) * dz A * dz B := by
    linear_combination f
  have b := congrArg norm a
  simp only [norm_mul,Complex.norm_conj] at b
  have c := mul_right_cancel₀ (norm_ne_zero_iff.mpr nz) b
  have den : 0 < ‖1-v*conj u‖ := by
    apply norm_pos_iff.mpr
    intro eq
    have t := congrArg norm (sub_eq_zero.mp eq)
    rw [norm_one,norm_mul,Complex.norm_conj] at t
    nlinarith [norm_nonneg v, norm_nonneg u]
  rw [norm_div,mul_comm (conj u) v] at bd
  have bd' := (div_le_iff₀ den).mp bd
  apply (le_of_mul_le_mul_right _ den)
  calc
    ‖dbar A‖ * ‖1-v*conj u‖ = ‖v-u‖ * ‖dz A‖ := c
    _ ≤ (r * ‖1-v*conj u‖) * ‖dz A‖ := mul_le_mul_of_nonneg_right bd' (norm_nonneg _)
    _ = (r * ‖dz A‖) * ‖1-v*conj u‖ := by ring

/-- Generalization of the normalized-sphere relative estimate to an
arbitrary open planar patch. Transfer through the Jacobian measure,
so a nonvanishing derivative is not needed on the entire source. -/
theorem relative_patch_bound {D : Set ℂ} {g f h : ℂ → ℂ}
    {u v : ℂ → ℂ} {r : ℝ}
    (op : IsOpen D) (ad : Admissible D g) (inj : InjOn g D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    (comp : EqOn (h ∘ g) f D)
    (eq : ∀ᵐ z : ℂ, z ∈ D →
      ‖u z‖ < 1 ∧ ‖v z‖ < 1 ∧
      dbar (fderiv ℝ g z) = u z * dz (fderiv ℝ g z) ∧
      DifferentiableAt ℝ f z ∧ dbar (fderiv ℝ f z) = v z * dz (fderiv ℝ f z) ∧
      ‖(v z-u z)/(1-conj (u z)*v z)‖ ≤ r) :
    ∀ᵐ w : ℂ, w ∈ g '' D → ‖dbar (fderiv ℝ h w)‖ ≤ r * ‖dz (fderiv ℝ h w)‖ := by
  have push := jacobian_image op ad inj og
    (eq.mono fun _ q hz => (jac_control (q hz).1 (q hz).2.2.1).1)
    (eq.mono fun _ q hz => (jac_control (q hz).1 (q hz).2.2.1).2)
  have m := (ad.jac_integrable op).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have mg := (ad.1.aemeasurable op.measurableSet (μ := volume)).mono_ac
    (withDensity_absolutelyContinuous _ (fun z => ENNReal.ofReal (jac (fderiv ℝ g z))))
  have me : MeasurableSet {w : ℂ | ‖dbar (fderiv ℝ h w)‖ ≤ r * ‖dz (fderiv ℝ h w)‖} := by
    have a := measurable_fderiv_apply_const ℝ h 1
    have b := measurable_fderiv_apply_const ℝ h Complex.I
    unfold dbar dz
    apply measurableSet_le <;> fun_prop
  apply (ae_restrict_iff' (og op Subset.rfl).measurableSet).mp
  rw [← push,ae_map_iff mg me,ae_withDensity_iff' m]
  apply (ae_restrict_iff' op.measurableSet).mpr
  filter_upwards [eq,ad.2.1] with z q dg zd j
  obtain ⟨su,sv,gu,df,fv,bd⟩ := q zd
  by_cases dh : DifferentiableAt ℝ h (g z)
  · have e : f =ᶠ[𝓝 z] h ∘ g :=
      (op.eventually_mem zd).mono fun w hw => (comp hw).symm
    have chain := ((dh.hasFDerivAt.comp z (dg zd).hasFDerivAt).congr_of_eventuallyEq e).fderiv
    rw [chain] at fv
    have nz : dz (fderiv ℝ g z) ≠ 0 := by
      intro zero
      apply j
      rw [jac_eq,gu,zero,mul_zero,norm_zero]
      simp
    exact relative_linear_bound _ _ nz su sv gu fv bd
  · rw [fderiv_zero_of_not_differentiableAt dh]
    simp [dbar,dz]

end Quasiconformal.Tensor
end
