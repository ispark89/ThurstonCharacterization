/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.TentTransition
public import Foundations.Quasiconformal.Weyl.JacobianImage

@[expose] public section
/-! # Almost everywhere decay of the relative dilatation -/
open Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped ComplexConjugate Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Beltrami
open Weyl

def relative (μ ν : Disk) : ℂ → ℂ :=
  affine ((solution μ).val.symm.trans (solution ν).val)

theorem relative_comp (μ ν : Disk) :
    relative μ ν ∘ (planeSolution μ) = (planeSolution ν) := by
  funext z
  let u := (solution μ).val
  let v := (solution ν).val
  change south (v (u.symm (south.symm (south (u ↑z))))) = south (v ↑z)
  rw [south.left_inv (finite_image (normalized μ).2.2 z),u.symm_apply_apply]

private theorem lin (L : ℂ →L[ℝ] ℂ) (d : ℂ) :
    L d = d.re * L 1 + d.im * L Complex.I := by
  have e : d = d.re • (1 : ℂ) + d.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  exact (congrArg L e).trans (by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul])

private theorem parts (A B : ℂ →L[ℝ] ℂ) :
    dz (A.comp B) = dz A * dz B + dbar A * conj (dbar B) ∧
    dbar (A.comp B) = dz A * dbar B + dbar A * conj (dz B) := by
  simp only [dz,dbar,ContinuousLinearMap.comp_apply,lin A (B 1),lin A (B Complex.I)]
  constructor <;> apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im] <;> simp <;> ring

private theorem bound (A B : ℂ →L[ℝ] ℂ) (nz : dz B ≠ 0) {v u : ℂ}
    (b : dbar B = u * dz B) (c : dbar (A.comp B) = v * dz (A.comp B))
    (small : ‖u‖ < 1) (lt : ‖v‖ < 1) :
    ‖dbar A‖ / ‖dz A‖ ≤ ‖v-u‖ / ‖1-v*conj u‖ := by
  by_cases z : dz A = 0
  · rw [z,norm_zero,div_zero]; positivity
  have p : 1 - v * conj u ≠ 0 := sub_ne_zero.mpr (by
    intro h
    have t := congrArg norm h
    rw [norm_one,norm_mul,Complex.norm_conj] at t
    nlinarith [norm_nonneg v])
  rw [(parts A B).1,(parts A B).2,b,map_mul] at c
  have e : dbar A * (1-v*conj u) * conj (dz B) = (v-u) * dz A * dz B := by
    linear_combination c
  have eq := congrArg norm e
  simp only [norm_mul,Complex.norm_conj] at eq
  exact ((div_eq_div_iff (norm_ne_zero_iff.mpr z) (norm_ne_zero_iff.mpr p)).mpr
    (mul_right_cancel₀ (norm_ne_zero_iff.mpr nz) eq)).le

private theorem small_ae (μ : Disk) : ∀ᵐ z : ℂ, ‖μ.val z‖ < 1 :=
  (ae_bound μ.val).mono fun _ h => h.trans_lt (mem_ball_zero_iff.mp μ.property)

private theorem plane_eq (μ : Disk) :
    ∀ᵐ z : ℂ, DifferentiableAt ℝ (planeSolution μ) z ∧
      dbar (fderiv ℝ (planeSolution μ) z) = μ.val z * dz (fderiv ℝ (planeSolution μ) z) :=
  (solves μ).2

theorem plane_admissible (μ : Disk) : Admissible univ (planeSolution μ) := by
  obtain ⟨_,qs⟩ := (solves μ).1
  have e : finitePlane (solution μ).val = univ := by
    apply eq_univ_of_forall
    intro z
    have h := finite_image (normalized μ).2.2 z
    rwa [south_source] at h
  have d := finite_admissible _ qs
  rw [e] at d
  exact d

/-- Transfer a property from source to target, excluding critical points
with the Jacobian weight. No inverse differentiability is required. -/
theorem plane_transfer (μ : Disk) {P : ℂ → Prop}
    (h : ∀ᵐ z : ℂ, dz (fderiv ℝ (planeSolution μ) z) ≠ 0 → P (planeSolution μ z)) :
    ∀ᵐ w : ℂ, P w := by
  let u := planeSolution μ
  have ad := plane_admissible μ
  have push := jacobian_image isOpen_univ ad u.injective.injOn
    (fun o _ => u.isOpenMap _ o)
    (((small_ae μ).and (plane_eq μ)).mono fun z hz _ => (jac_control hz.1 hz.2.2).1)
    (((small_ae μ).and (plane_eq μ)).mono fun z hz _ => (jac_control hz.1 hz.2.2).2)
  rw [image_univ,u.surjective.range_eq,Measure.restrict_univ] at push
  have meas := (ad.jac_integrable isOpen_univ).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [Measure.restrict_univ] at meas
  rw [← push,u.measurableEmbedding.ae_map_iff,ae_withDensity_iff' meas]
  filter_upwards [h] with z hz hj
  apply hz
  intro zero
  apply hj
  rw [jac_eq,zero,norm_zero]
  apply ENNReal.ofReal_eq_zero.mpr
  simp

theorem relative_ratio {μ : Disk} {a : ℕ → Disk}
    (conv : ∀ᵐ z : ℂ, Tendsto (fun n => (a n).val z) atTop (𝓝 (μ.val z))) :
    ∀ᵐ w : ℂ, Tendsto (fun n => ‖dbar (fderiv ℝ (relative μ (a n)) w)‖ /
      ‖dz (fderiv ℝ (relative μ (a n)) w)‖) atTop (𝓝 0) := by
  apply plane_transfer μ
  filter_upwards [conv,plane_eq μ,small_ae μ,ae_all_iff.mpr (fun n =>
    (small_ae (a n)).and (plane_eq (a n)))] with z lim eq small all nz
  have d : 1 - μ.val z * conj (μ.val z) ≠ 0 := sub_ne_zero.mpr (by
    intro e
    have t := congrArg norm e
    rw [norm_one,norm_mul,Complex.norm_conj] at t
    nlinarith [norm_nonneg (μ.val z)])
  have l := (lim.sub_const (μ.val z)).norm.div
    ((lim.mul_const (conj (μ.val z))).const_sub 1).norm (norm_ne_zero_iff.mpr d)
  rw [sub_self,norm_zero,zero_div] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
    (fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  intro n
  by_cases df : DifferentiableAt ℝ (relative μ (a n)) (planeSolution μ z)
  · have e := (all n).2.2
    have eqn := fderiv_comp z df eq.1
    rw [relative_comp] at eqn
    rw [eqn] at e
    exact bound _ _ nz eq.2 e small (all n).1
  · dsimp only [Pi.div_apply]
    rw [fderiv_zero_of_not_differentiableAt df]
    rw [show dz (0 : ℂ →L[ℝ] ℂ) = 0 by simp [dz], norm_zero, div_zero]
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The relative Beltrami coefficient is small in L∞ when the two source
coefficients are close in L∞. The proof transfers the pointwise chain
rule through the Jacobian, so no differentiability of the inverse is assumed. -/
theorem relative_bound (μ ν : Disk) {k : ℝ} (hk : 0 ≤ k) (kl : k < 1)
    (hm : ‖μ.val‖ ≤ k) (hn : ‖ν.val‖ ≤ k) :
    ∀ᵐ w : ℂ, ‖dbar (fderiv ℝ (relative μ ν) w)‖ ≤
      (‖ν.val - μ.val‖ / (1-k^2)) * ‖dz (fderiv ℝ (relative μ ν) w)‖ := by
  apply plane_transfer μ
  filter_upwards [plane_eq μ,plane_eq ν,ae_bound μ.val,ae_bound ν.val,
    ae_bound (ν.val - μ.val),Lp.coeFn_sub ν.val μ.val] with z em en bm bn bd eq nz
  have dm := bm.trans hm
  have dn := bn.trans hn
  have dd : ‖ν.val z - μ.val z‖ ≤ ‖ν.val - μ.val‖ := by
    rwa [eq] at bd
  have den : 0 < 1-k^2 := by nlinarith
  by_cases df : DifferentiableAt ℝ (relative μ ν) (planeSolution μ z)
  · let A := fderiv ℝ (relative μ ν) (planeSolution μ z)
    let B := fderiv ℝ (planeSolution μ) z
    have e := en.2
    have eqn := fderiv_comp z df em.1
    rw [relative_comp] at eqn
    change fderiv ℝ (planeSolution ν) z = A.comp B at eqn
    rw [eqn,(parts A B).1,(parts A B).2] at e
    have eb : dbar B = μ.val z * dz B := em.2
    rw [eb,map_mul] at e
    have a : dbar A * (1-ν.val z * conj (μ.val z)) * conj (dz B) =
        (ν.val z-μ.val z) * dz A * dz B := by linear_combination e
    have b := congrArg norm a
    simp only [norm_mul,Complex.norm_conj] at b
    have c := mul_right_cancel₀ (norm_ne_zero_iff.mpr nz) b
    have low : 1-k^2 ≤ ‖1-ν.val z * conj (μ.val z)‖ := by
      have h := norm_sub_norm_le (1:ℂ) (ν.val z * conj (μ.val z))
      rw [norm_one,norm_mul,Complex.norm_conj] at h
      have prod := mul_le_mul dn dm (norm_nonneg _) hk
      nlinarith
    change ‖dbar A‖ ≤ _ * ‖dz A‖
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ den).mpr
    calc
      ‖dbar A‖ * (1-k^2) ≤ ‖dbar A‖ * ‖1-ν.val z * conj (μ.val z)‖ :=
        mul_le_mul_of_nonneg_left low (norm_nonneg _)
      _ = ‖ν.val z-μ.val z‖ * ‖dz A‖ := c
      _ ≤ ‖ν.val - μ.val‖ * ‖dz A‖ := mul_le_mul_of_nonneg_right dd (norm_nonneg _)
  · rw [fderiv_zero_of_not_differentiableAt df]
    simp [dbar,dz]

/-- Exact relative coefficient estimate for the normalized solutions.
Unlike relative_bound this retains the pointwise denominator, which is
essential in Gardiner's strict norm-decreasing variation. -/
theorem relative_bound_of_pointwise (μ ν : Disk) {r : ℝ}
    (h : ∀ᵐ z : ℂ, ‖(ν.val z-μ.val z)/(1-conj (μ.val z)*ν.val z)‖ ≤ r) :
    ∀ᵐ w : ℂ, ‖dbar (fderiv ℝ (relative μ ν) w)‖ ≤
      r * ‖dz (fderiv ℝ (relative μ ν) w)‖ := by
  apply plane_transfer μ
  filter_upwards [plane_eq μ,plane_eq ν,small_ae μ,small_ae ν,h] with z em en sm sn bd nz
  by_cases df : DifferentiableAt ℝ (relative μ ν) (planeSolution μ z)
  · let A := fderiv ℝ (relative μ ν) (planeSolution μ z)
    let B := fderiv ℝ (planeSolution μ) z
    have e := en.2
    have eqn := fderiv_comp z df em.1
    rw [relative_comp] at eqn
    change fderiv ℝ (planeSolution ν) z = A.comp B at eqn
    rw [eqn,(parts A B).1,(parts A B).2] at e
    have eb : dbar B = μ.val z * dz B := em.2
    rw [eb,map_mul] at e
    have a : dbar A * (1-ν.val z * conj (μ.val z)) * conj (dz B) =
        (ν.val z-μ.val z) * dz A * dz B := by linear_combination e
    have b := congrArg norm a
    simp only [norm_mul,Complex.norm_conj] at b
    have c := mul_right_cancel₀ (norm_ne_zero_iff.mpr nz) b
    have den : 0 < ‖1-ν.val z * conj (μ.val z)‖ := by
      apply norm_pos_iff.mpr
      intro e
      have t := congrArg norm (sub_eq_zero.mp e)
      rw [norm_one,norm_mul,Complex.norm_conj] at t
      nlinarith [norm_nonneg (ν.val z),norm_nonneg (μ.val z)]
    rw [norm_div,mul_comm (conj (μ.val z)) (ν.val z)] at bd
    have bd' := (div_le_iff₀ den).mp bd
    change ‖dbar A‖ ≤ r * ‖dz A‖
    have hh : ‖dbar A‖ * ‖1-ν.val z * conj (μ.val z)‖ ≤
        (r * ‖dz A‖) * ‖1-ν.val z * conj (μ.val z)‖ := by
      calc
        ‖dbar A‖ * ‖1-ν.val z * conj (μ.val z)‖ = ‖ν.val z-μ.val z‖ * ‖dz A‖ := c
        _ ≤ (r * ‖1-ν.val z * conj (μ.val z)‖) * ‖dz A‖ :=
          mul_le_mul_of_nonneg_right bd' (norm_nonneg _)
        _ = (r * ‖dz A‖) * ‖1-ν.val z * conj (μ.val z)‖ := by ring
    exact le_of_mul_le_mul_right hh den
  · rw [fderiv_zero_of_not_differentiableAt df]
    simp [dbar,dz]


end Surface.Beltrami
end
