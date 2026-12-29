/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.PositivePlane
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

open Surface Thurston Thurston.Sphere
open scoped Thurston.Sphere OnePoint

def northMap (w : Y ≃ₜ Y) : ℂ → ℂ := north ∘ w ∘ north.symm

def northCoeff (μ : Coeff) (z : ℂ) :=
  μ z⁻¹ * conj (deriv (Inv.inv : ℂ → ℂ) z) / deriv (Inv.inv : ℂ → ℂ) z

theorem northMap_extend (f : ℂ ≃ₜ ℂ) (fz : f 0 = 0) :
    northMap f.onePointCongr = fun z : ℂ => (f z⁻¹)⁻¹ := by
  funext z
  by_cases h : z = 0
  · subst z
    simp only [northMap,comp_apply,north_symm_zero,inv_zero,fz]
    rfl
  have a : north.symm z = ((z⁻¹ : ℂ) : Y) := by
    change fromNorth z = _
    simp [fromNorth,h]
  simp only [northMap,comp_apply,a]
  rfl

theorem north_equation {μ : Coeff} (small : ‖μ‖ < 1) {f : ℂ ≃ₜ ℂ}
    (a : NormalPlane μ f) :
    let G := northMap f.onePointCongr
    ∀ᵐ z : ℂ, DifferentiableAt ℝ G z ∧
      dbar (fderiv ℝ G z) = northCoeff μ z * dz (fderiv ℝ G z) ∧
      ‖fderiv ℝ G z‖^2 ≤ ((1+‖μ‖)/(1-‖μ‖)) * jac (fderiv ℝ G z) := by
  rw [northMap_extend f a.1]
  intro G
  let j : ℂ → ℂ := Inv.inv
  have pull := ae_preimage_on_regular j (ae_iff.mp (a.2.2.2.and (ae_bound μ)))
  filter_upwards [pull,(volume : Measure ℂ).ae_ne (0:ℂ)] with z p nz
  have aj : AnalyticAt ℂ j z := analyticAt_id.inv nz
  have dn : deriv j z ≠ 0 := SphereQuadratic.derivative_of_injective aj
    Filter.univ_mem (show Injective j from inv_injective).injOn
  obtain ⟨h,b⟩ := not_not.mp (p ⟨_,aj.hasStrictDerivAt,dn⟩)
  have d : HasFDerivAt j (Slope (deriv j z)) z :=
    aj.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have dc := h.1.hasFDerivAt.comp z d
  have e : dbar (fderiv ℝ (f ∘ j) z) = northCoeff μ z * dz (fderiv ℝ (f ∘ j) z) := by
    rw [dc.fderiv,(slope_pre _ _).1,(slope_pre _ _).2,h.2]
    change μ (j z) * _ * _ = (μ (j z) * conj (deriv j z) / deriv j z) * _
    field_simp
  have nf : f (j z) ≠ 0 := fun he => inv_ne_zero nz (f.injective (he.trans a.1.symm))
  have r := equation_post (f := ⇑f ∘ j) (g := j) ⟨dc.differentiableAt,e⟩ (differentiableAt_id.inv nf)
  have l : ‖northCoeff μ z‖ ≤ ‖μ‖ := by
    change ‖μ (j z) * conj (deriv j z) / deriv j z‖ ≤ _
    rw [norm_div,norm_mul,norm_conj,mul_div_assoc,div_self (norm_ne_zero_iff.mpr dn),mul_one]
    exact b
  refine ⟨r.1,r.2,?_⟩
  have eq : dbar (fderiv ℝ G z) = northCoeff μ z * dz (fderiv ℝ G z) := r.2
  rw [exact_norm _ _ eq,jac_eq,eq,norm_mul,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr small)]
  have le := mul_le_mul_of_nonneg_right l (show 0 ≤ 2*(1+‖northCoeff μ z‖)*‖dz (fderiv ℝ G z)‖^2 by positivity)
  linarith

end Quasiconformal.AhlforsBers
end
