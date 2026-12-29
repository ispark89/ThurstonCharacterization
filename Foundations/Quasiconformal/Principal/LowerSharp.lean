/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.LowerInverse
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami Quasiconformal.Rings

/-- The area formula for the inverse gives differentiability of the inverse
at almost every forward image. The chain rule rules out a zero derivative. -/
theorem NormalPlane.dz_ne {μ : Coeff} (small : ‖μ‖ < 1) {f : ℂ ≃ₜ ℂ}
    (a : NormalPlane μ f) : ∀ᵐ z : ℂ, dz (fderiv ℝ f z) ≠ 0 := by
  obtain ⟨ν,b,c⟩ := a.inverse small
  let u := f.symm
  have ad := c.2.2.1
  have push := jacobian_image isOpen_univ ad u.injective.injOn
    (fun o _ => u.isOpenMap _ o)
    (((ae_bound ν).and c.2.2.2).mono fun z h _ =>
      (jac_control (h.1.trans_lt (b.trans_lt small)) h.2.2).1)
    (((ae_bound ν).and c.2.2.2).mono fun z h _ =>
      (jac_control (h.1.trans_lt (b.trans_lt small)) h.2.2).2)
  rw [image_univ,u.surjective.range_eq,Measure.restrict_univ] at push
  have meas := (ad.jac_integrable isOpen_univ).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [Measure.restrict_univ] at meas
  have di : ∀ᵐ z : ℂ, DifferentiableAt ℝ f.symm (f z) := by
    rw [← push,u.measurableEmbedding.ae_map_iff,ae_withDensity_iff' meas]
    filter_upwards [c.2.2.2] with z h _
    simpa [u] using h.1
  filter_upwards [a.2.2.2,di] with z d h zero
  have zz : fderiv ℝ f z = 0 := norm_eq_zero.mp (by
    rw [exact_norm _ _ d.2,zero,norm_zero,mul_zero])
  have p := h.hasFDerivAt.comp z d.1.hasFDerivAt
  rw [show ⇑f.symm ∘ f = id from funext f.symm_apply_apply,zz] at p
  have t := p.fderiv
  rw [fderiv_id] at t
  exact one_ne_zero (by simpa using DFunLike.congr_fun t (1:ℂ) : (1:ℂ) = 0)

theorem NormalPlane.ring_lower {μ : Coeff} (small : ‖μ‖ < 1) {f : ℂ ≃ₜ ℂ}
    (a : NormalPlane μ f) {K : ℝ} (q : RingOn K univ f) :
    (1+‖μ‖)/(1-‖μ‖) ≤ K := by
  have p := q.1
  apply (dil_le_iff small p).mpr
  apply Lp.norm_le_of_ae_bound_top (div_nonneg (by linarith) (by linarith))
  filter_upwards [ae_bound μ,a.2.2.2,a.dz_ne small] with z l h nz
  have b := q.sharp_ratio isOpen_univ f.continuous.continuousOn f.injective.injOn
    z trivial h.1 (jac_control (l.trans_lt small) h.2).1
  rw [h.2,norm_mul] at b
  exact le_of_mul_le_mul_right b (norm_pos_iff.mpr nz)

open Surface Thurston Thurston.Sphere
open scoped Manifold Thurston.Sphere OnePoint

theorem SphereAnalytic.ring_lower {μ : Coeff} (small : ‖μ‖ < 1) {w : Y ≃ₜ Y}
    (a : SphereAnalytic μ w) {K : ℝ} (q : SphereQuadratic.RingQC K w) :
    (1+‖μ‖)/(1-‖μ‖) ≤ K := by
  let f := restrictSphere w a.1.2.2
  have b : NormalPlane μ f := by
    refine ⟨?_,?_,a.2.2.1,a.2.1⟩
    · change south (w ↑(0:ℂ)) = 0
      rw [a.1.1,south_coe]
    · change south (w ↑(1:ℂ)) = 1
      rw [a.1.2.1,south_coe]
  apply b.ring_lower small
  have ds : OpenPartialHomeomorph.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) south := by
    rw [← chart_coe 0]
    exact mdifferentiable_chart _
  have dh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) south.symm univ := by
    apply ds.2.mono
    intro z _
    have e := south.map_source (show (↑z : Y) ∈ south.source by
      rw [south_source]; exact OnePoint.coe_ne_infty _)
    rwa [south_coe] at e
  have chk := q.toFT.patch dh OnePoint.coe_injective.injOn ((0 : ℂ) : Y)
  rw [chart_coe] at chk
  exact (chk (fun z _ => finite_image a.1.2.2 z)).1

end Quasiconformal.AhlforsBers
end
