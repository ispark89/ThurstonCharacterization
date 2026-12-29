/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.TentTransition
public import Foundations.Quasiconformal.Beltrami.RatioGerm
public import Foundations.SurfaceTopology.Isotopy.MotionPaths
public import Foundations.TeichmullerSpaces.Gardiner.SphereRelative

@[expose] public section
/-! # An essential-supremum estimate for finite tent corrections

A displacement of size o(t) changes the source Beltrami coefficient by
o(t). This is an estimate on the actual corrected normalized solution,
not a coordinate chart on Teichmüller space. -/
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Manifold Thurston.Sphere OnePoint unitInterval
noncomputable section
namespace Surface.Beltrami
open Weyl
open Quasiconformal.Tensor (quotient measurable_quotient)

theorem tent_correct_coefficient {ι : Type} [Fintype ι] (μ : Disk)
    (p : ι → ℂ) {R : ℝ} (hr : 0 < R) (d : ι → ℂ)
    (sm : Tent.size d < R) (small : R⁻¹ * Tent.size d < 1/8)
    (bound : ‖μ.val‖ + 8*(R⁻¹ * Tent.size d) < 1)
    (fix : Normalized ((solution μ).val.trans (Tent.maps p R d))) :
    ∃ ω : Disk, ‖ω.val-μ.val‖ ≤ 8*(R⁻¹ * Tent.size d) ∧
      (solution ω).val = (solution μ).val.trans (Tent.maps p R d) := by
  classical
  let g := (solution μ).val
  let f := Tent.plane p R d ∘ affine g
  let δ := R⁻¹ * Tent.size d
  have dn : 0 ≤ δ := mul_nonneg (inv_nonneg.mpr hr.le)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have ml : ‖μ.val‖ < 1 := mem_ball_zero_iff.mp μ.property
  have un : finitePlane g = univ := by
    apply eq_univ_of_forall
    intro z
    have h := finite_image (normalized μ).2.2 z
    rwa [south_source] at h
  have ad := plane_admissible μ
  have e := Tent.post_deriv (D := univ) isOpen_univ ad p hr
  rw [Measure.restrict_univ] at e
  let v (z : ℂ) : ℂ := if dz (fderiv ℝ f z) = 0 then μ.val z else quotient f z
  have m : AEMeasurable v volume := by
    have mz : Measurable (fun z : ℂ => dz (fderiv ℝ f z)) := by
      unfold dz
      exact (measurable_fderiv_apply_const ℝ f 1).sub
        ((measurable_fderiv_apply_const ℝ f Complex.I).const_mul Complex.I) |>.div_const 2
    exact ((Lp.stronglyMeasurable μ.val).measurable.piecewise
      (mz (measurableSet_singleton (0:ℂ))) (measurable_quotient f)).aemeasurable
  have eq : ∀ᵐ z : ℂ, dbar (fderiv ℝ f z) = v z * dz (fderiv ℝ f z) ∧
      ‖v z - μ.val z‖ ≤ 8*δ := by
    filter_upwards [e,(solves μ).2,ae_bound μ.val] with z ez sol bz
    have bw : ‖μ.val z‖ < 1 := bz.trans_lt ml
    exact close_ratio bw sol.2 dn small (fun a => (ez a).2 d)
  have vb : ∀ᵐ z : ℂ, ‖v z‖ ≤ ‖μ.val‖+8*δ := by
    filter_upwards [eq,ae_bound μ.val] with z e b
    exact (norm_le_norm_sub_add _ _).trans (by linarith [e.2])
  let lp := memLp_top_of_bound m.aestronglyMeasurable (‖μ.val‖+8*δ) vb
  let w := lp.toLp v
  have wn : ‖w‖ ≤ ‖μ.val‖+8*δ := by
    apply Lp.norm_le_of_ae_bound_top (by positivity)
    filter_upwards [lp.coeFn_toLp,vb] with z he hb
    exact he.symm ▸ hb
  let ω : Disk := ⟨w,mem_ball_zero_iff.mpr (wn.trans_lt bound)⟩
  have close : ‖ω.val - μ.val‖ ≤ 8*δ := by
    apply Lp.norm_le_of_ae_bound_top (by positivity)
    filter_upwards [Lp.coeFn_sub w μ.val,lp.coeFn_toLp,eq] with z h h' e
    rw [h,Pi.sub_apply,h']
    exact e.2
  have eq' : ∀ᵐ z : ℂ, dbar (fderiv ℝ f z) =
      ω.val z * dz (fderiv ℝ f z) := by
    filter_upwards [eq,lp.coeFn_toLp] with z h eq
    rw [show ω.val z = v z from eq]
    exact h.1
  have hol := tent_transition g (solution_dilatation μ).1 p hr sm ω eq'
  let u := g.trans (Tent.maps p R d)
  let h := (solution ω).val.symm.trans u
  have normω := normalized ω
  have fix' (x : Y) (hx : u x = x) (hy : (solution ω).val x = x) : h x = x := by
    change u ((solution ω).val.symm x) = x
    rw [(solution ω).val.symm_apply_eq.mpr hy.symm,hx]
  have idh := fixes_three hol
    (OnePoint.coe_injective.ne (zero_ne_one : (0:ℂ) ≠ 1))
    (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _)
    (fix' _ fix.1 normω.1) (fix' _ fix.2.1 normω.2.1)
    (fix' _ fix.2.2 normω.2.2)
  refine ⟨ω,close,?_⟩
  ext x
  have e' := idh ((solution ω).val x)
  simpa [h] using e'.symm

end Surface.Beltrami
end
