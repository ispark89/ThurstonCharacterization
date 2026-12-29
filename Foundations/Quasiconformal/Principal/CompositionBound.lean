/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.InversionLimit
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

def AtBound (K : ℝ) (f : ℂ → ℂ) (x : ℂ) :=
  ContDiffAt ℝ 1 f x ∧ ‖fderiv ℝ f x‖^2 ≤ K * jac (fderiv ℝ f x)

theorem det_jacobian (L : ℂ →L[ℝ] ℂ) : L.det = jac L := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,coe_basisOneI,coe_basisOneI_repr,jac]
  ring

theorem AtBound.comp {K J : ℝ} {f g : ℂ → ℂ} {z : ℂ}
    (a : AtBound J g (f z)) (b : AtBound K f z) : AtBound (J*K) (g ∘ f) z := by
  refine ⟨a.1.comp z b.1,?_⟩
  rw [fderiv_comp z (a.1.differentiableAt one_ne_zero) (b.1.differentiableAt one_ne_zero)]
  let A := fderiv ℝ g (f z)
  let B := fderiv ℝ f z
  have det : jac (A.comp B) = jac A * jac B := by
    rw [← det_jacobian,← det_jacobian,← det_jacobian]
    exact LinearMap.det_comp _ _
  apply (pow_le_pow_left₀ (norm_nonneg _) (A.opNorm_comp_le B) 2).trans
  change (‖A‖*‖B‖)^2 ≤ J*K*jac (A.comp B)
  rw [mul_pow,det,mul_mul_mul_comm J K]
  exact mul_le_mul a.2 b.2 (sq_nonneg _) ((sq_nonneg _).trans a.2)

abbrev Slope (a : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ

theorem slope_parts (a : ℂ) : dz (Slope a) = a ∧ dbar (Slope a) = 0 := by
  change (1*a-I*(I*a))/2 = a ∧ (1*a+I*(I*a))/2 = 0
  rw [← mul_assoc,← sq,I_sq]
  constructor <;> ring

theorem analytic_bound {f : ℂ → ℂ} {x : ℂ} (a : AnalyticAt ℂ f x) : AtBound 1 f x := by
  have h : HasFDerivAt f (Slope (deriv f x)) x :=
    a.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  refine ⟨a.contDiffAt.restrict_scalars ℝ,?_⟩
  rw [h.fderiv,exact_norm _ 0 (by rw [(slope_parts _).2,zero_mul]),jac_eq,(slope_parts _).2]
  simp

theorem center_bound {f : ℂ ≃ₜ ℂ} {K : ℝ} {x : ℂ} (a : AtBound K f x) :
    AtBound K (centered f) x := by
  have d : fderiv ℝ (centered f) x = fderiv ℝ f x :=
    ((a.1.differentiableAt one_ne_zero).hasFDerivAt.sub_const (f 0)).fderiv
  exact ⟨a.1.sub contDiffAt_const,by rw [d]; exact a.2⟩

theorem inverted_bound {g : ℂ ≃ₜ ℂ} {K : ℝ} (kp : 1 ≤ K)
    (a : ∀ x, AtBound K g x) (h : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ g z)
    (z : ℂ) : AtBound K (inverted g) z := by
  by_cases nz : z = 0
  · subst z
    have b := analytic_bound (analytic_inverted_zero h)
    have le := b.2
    rw [one_mul] at le
    exact ⟨b.1,le.trans (le_mul_of_one_le_left ((sq_nonneg _).trans le) kp)⟩
  have inv (x : ℂ) (hx : x ≠ 0) : AtBound 1 (fun w : ℂ => w⁻¹) x :=
    analytic_bound (analyticAt_id.inv hx)
  have l := (center_bound (a z⁻¹)).comp (inv z nz)
  have b := (inv _ (center_ne g (inv_ne_zero nz))).comp (f := ⇑(centered g) ∘ Inv.inv) (z := z) l
  rw [one_mul,mul_one] at b
  exact b

def PlaneEquation (μ : Coeff) (f : ℂ → ℂ) :=
  ∀ᵐ z : ℂ, DifferentiableAt ℝ f z ∧ dbar (fderiv ℝ f z) = μ z * dz (fderiv ℝ f z)

theorem outside_hol {g : ℂ ≃ₜ ℂ} {μ : Coeff} {R : ℝ} (s : Supported R μ)
    (a : Admissible univ g) (e : PlaneEquation μ g) :
    ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ g z := by
  have o : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have d := hol_off a o (by
    filter_upwards [s,e] with z h b hz
    rw [b.2,h (by rw [mem_ball_zero_iff]; exact not_lt.mpr (le_of_lt hz)),zero_mul])
  filter_upwards [eventually_cobounded_le_norm (R+1)] with z h
  exact d.differentiableAt (o.mem_nhds (show R < ‖z‖ by linarith))

end Quasiconformal.AhlforsBers
end
