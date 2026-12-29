/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.ExteriorCoefficient
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

open Thurston Thurston.Sphere Surface.SphereQuadratic
open scoped Thurston.Sphere OnePoint

theorem slope_pre (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    dz (L.comp (Slope a)) = dz L * a ∧ dbar (L.comp (Slope a)) = dbar L * conj a := by
  let R (x : Y) := ((south x * a : ℂ) : Y)
  have d : Surface.SphereQuadratic.localDeriv R ((0 : ℂ) : Y) = a := by
    simp only [Surface.SphereQuadratic.localDeriv,R,chart_coe,south_symm,south_coe]
    simp
  have e := wirtinger_comp L R 0
  rw [AreaFormula.jac,d] at e
  exact e

theorem equation_post {f g : ℂ → ℂ} {z m : ℂ}
    (h : DifferentiableAt ℝ f z ∧ dbar (fderiv ℝ f z) = m * dz (fderiv ℝ f z))
    (a : DifferentiableAt ℂ g (f z)) :
    DifferentiableAt ℝ (g ∘ f) z ∧ dbar (fderiv ℝ (g ∘ f) z) = m * dz (fderiv ℝ (g ∘ f) z) := by
  have d : HasFDerivAt g (Slope (deriv g (f z))) (f z) :=
    a.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have e := d.comp z h.1.hasFDerivAt
  have p (L : ℂ →L[ℝ] ℂ) (b : ℂ) :
      dz ((Slope b).comp L) = dz L * b ∧ dbar ((Slope b).comp L) = dbar L * b := by
    have app (x : ℂ) : ((Slope b).comp L) x = L x * b := rfl
    simp only [dz,dbar,app]
    constructor <;> ring
  exact ⟨e.differentiableAt,by rw [e.fderiv,(p _ _).1,(p _ _).2,h.2,mul_assoc]⟩

theorem glue_equation (μ ν : Coeff) (f g : ℂ ≃ₜ ℂ) (fz : f 0 = 0)
    (af : Admissible univ f) (ag : Admissible univ g)
    (ef : PlaneEquation (diskCoeff 1 μ) f) (eg : PlaneEquation ν g)
    (res : ∀ᵐ w : ℂ, (‖outerBack f w‖ < 1 → ν w = 0) ∧
        (1 < ‖outerBack f w‖ → ‖μ (outerBack f w)‖ ≤ ‖μ‖ →
          ν w = μ (outerBack f w) * deriv (outerChart f) (outerBack f w) /
            conj (deriv (outerChart f) (outerBack f w)))) :
    PlaneEquation μ (f.trans (inverted g)) := by
  let H := outerChart f
  have inj : Injective H := LeftInverse.injective (g := outerBack f) (outer_left f)
  have a : Admissible univ (centered g) := ag.comp isOpen_univ (φ := fun x => x - g 0) (contDiff_id.sub contDiff_const)
  let D := interior {w : ℂ | ‖outerBack f w‖ < 1}
  have hol : DifferentiableOn ℂ (centered g) D := by
    apply hol_off a isOpen_interior
    filter_upwards [centered_equation eg,res] with w e r h
    rw [e.2,r.1 (interior_subset h),zero_mul]
  have both := res.and (centered_equation eg)
  have pull := ae_preimage_on_regular H (ae_iff.mp both)
  have sph : ∀ᵐ z : ℂ, z ∉ sphere (0:ℂ) 1 :=
    compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume _ _)
  filter_upwards [ef,diskForcing_ae ⊤ 1 μ,pull,sph,ae_bound μ,(volume : Measure ℂ).ae_ne (0:ℂ)]
    with z h d p ns b nz
  have nf : f z ≠ 0 := fun e => nz (f.injective (e.trans fz.symm))
  have nh : H z ≠ 0 := inv_ne_zero nf
  have ng := center_ne g nh
  rcases lt_or_gt_of_ne (show ‖z‖ ≠ 1 by simpa [mem_sphere] using ns) with l|l
  · have v : H z ∈ D := by
      apply mem_interior_iff_mem_nhds.mpr
      have c : ContinuousAt (outerBack f) (H z) :=
        f.symm.continuous.continuousAt.comp (continuousAt_id.inv₀ nh)
      exact c.norm (gt_mem_nhds (by simpa [H] using l))
    have t : DifferentiableAt ℂ (inverted g) (f z) :=
      ((hol.differentiableAt (isOpen_interior.mem_nhds v)).comp (f z)
        (differentiableAt_id.inv nf)).inv ng
    have y : diskCoeff 1 μ z = μ z := d.trans (indicator_of_mem (mem_ball_zero_iff.mpr l) _)
    rw [y] at h
    exact equation_post (f := f) (g := inverted g) h t
  · have ah := outer_analytic fz af ef l
    have dn : deriv H z ≠ 0 := Surface.SphereQuadratic.derivative_of_injective ah
      Filter.univ_mem inj.injOn
    have ok := p ⟨_,ah.hasStrictDerivAt,dn⟩
    have ⟨r,c⟩ := not_not.mp ok
    have y := r.2
    simp only [H,outer_left] at y
    have ec : dbar (fderiv ℝ (centered g) (H z)) =
        μ z * deriv H z / conj (deriv H z) * dz (fderiv ℝ (centered g) (H z)) := by
      rw [c.2]; exact congrArg (· * _) (y l b)
    have dh : HasFDerivAt H (Slope (deriv H z)) z :=
      ah.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have dc := c.1.hasFDerivAt.comp z dh
    apply equation_post (f := ⇑(centered g) ∘ H) (g := Inv.inv) _ (differentiableAt_id.inv ng)
    refine ⟨dc.differentiableAt,?_⟩
    rw [dc.fderiv,(slope_pre _ _).1,(slope_pre _ _).2,ec]
    have nn : conj (deriv H z) ≠ 0 := by simpa using dn
    field_simp

end Quasiconformal.AhlforsBers
end
