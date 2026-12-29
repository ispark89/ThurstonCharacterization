/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.InverseParts
public import Foundations.Quasiconformal.Weyl.SobolevCore

@[expose] public section
/-! # Transport of the inverse equation to the image domain

The Jacobian measure of an open embedding pushes forward to area.
This turns integration by parts in source coordinates into the weak
derivative identity on the image and transfers the dilatation bound. -/
open Complex Set Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Surface.Weyl
open Beltrami

variable {D : Set ℂ} {g f : ℂ → ℂ}

private theorem transport_integral (op : IsOpen D) (hg : Admissible D g)
    (nn : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ g z))
    (push : Measure.map g ((volume.restrict D).withDensity
      (fun z => ENNReal.ofReal (jac (fderiv ℝ g z)))) = volume.restrict (g '' D))
    (h : ℂ → ℂ) (mh : AEMeasurable h (volume.restrict (g '' D))) :
    (∫ y in g '' D, h y) = ∫ z in D, h (g z) * (jac (fderiv ℝ g z) : ℂ) := by
  have m : Measurable (fun z => ENNReal.ofReal (jac (fderiv ℝ g z))) := by
    have b := measurable_fderiv_apply_const ℝ g 1
    have c := measurable_fderiv_apply_const ℝ g I
    unfold jac
    fun_prop
  have mg := (hg.1.aemeasurable op.measurableSet (μ := volume)).mono_ac
    (withDensity_absolutelyContinuous _ (fun z => ENNReal.ofReal (jac (fderiv ℝ g z))))
  rw [← push] at mh ⊢
  rw [integral_map mg mh.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ m.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem op.measurableSet,ae_restrict_of_ae nn] with z hz hn
  rw [ENNReal.toReal_ofReal (hn hz),Complex.real_smul,mul_comm]

/-- The inverse derivative in a fixed direction is a weak derivative
of the continuous inverse on the image domain. -/
theorem inverse_weak (op : IsOpen D) (hg : Admissible D g) (inj : InjOn g D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    (cf : ContinuousOn f (g '' D)) (inv : LeftInvOn f g D)
    (nn : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ g z))
    (zero : ∀ᵐ z : ℂ, z ∈ D → jac (fderiv ℝ g z) = 0 → fderiv ℝ g z = 0)
    (push : Measure.map g ((volume.restrict D).withDensity
      (fun z => ENNReal.ofReal (jac (fderiv ℝ g z)))) = volume.restrict (g '' D))
    (a : ℂ) : IsWeakPartial (g '' D) f a (fun y => invD (fderiv ℝ g (f y)) a) := by
  intro φ hp cp sub
  have mf := cf.aemeasurable (og op Subset.rfl).measurableSet (μ := volume)
  have md : Measurable (fun z => invD (fderiv ℝ g z) a) := by
    have b := measurable_fderiv_apply_const ℝ g 1
    have c := measurable_fderiv_apply_const ℝ g I
    unfold invD dz dbar jac
    fun_prop
  rw [transport_integral op hg nn push (fun y => f y * fderiv ℝ φ y a)
    (mf.mul ((hp.continuous_fderiv one_ne_zero).clm_apply continuous_const).aemeasurable),
    transport_integral op hg nn push (fun y => invD (fderiv ℝ g (f y)) a * φ y) ((md.comp_aemeasurable mf).mul hp.continuous.aemeasurable),
    inverse_parts op hg inj og zero inv φ hp cp sub a]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem op.measurableSet] with z hz
  simp only [inv hz]

/-- The forward differential evaluated at inverse points retains its
a.e. norm inequality. The measurable extension is only used for transport. -/
theorem inverse_bound (op : IsOpen D) (hg : Admissible D g) (_inj : InjOn g D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    (cf : ContinuousOn f (g '' D)) (inv : LeftInvOn f g D)
    (_nn : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ g z))
    (_zero : ∀ᵐ z : ℂ, z ∈ D → jac (fderiv ℝ g z) = 0 → fderiv ℝ g z = 0)
    (push : Measure.map g ((volume.restrict D).withDensity
      (fun z => ENNReal.ofReal (jac (fderiv ℝ g z)))) = volume.restrict (g '' D))
    {k : ℝ} (bd : ∀ᵐ z : ℂ, z ∈ D →
      ‖dbar (fderiv ℝ g z)‖ ≤ k * ‖dz (fderiv ℝ g z)‖) :
    ∀ᵐ y : ℂ, y ∈ g '' D →
      ‖dbar (fderiv ℝ g (f y))‖ ≤ k * ‖dz (fderiv ℝ g (f y))‖ := by
  classical
  let F := (g '' D).piecewise f (fun _ => 0)
  have ms := (og op Subset.rfl).measurableSet
  have mf : Measurable F := cf.measurable_piecewise continuousOn_const ms
  have mg := (hg.1.aemeasurable op.measurableSet (μ := volume)).mono_ac
    (withDensity_absolutelyContinuous _ (fun z => ENNReal.ofReal (jac (fderiv ℝ g z))))
  have me : MeasurableSet {y | ‖dbar (fderiv ℝ g (F y))‖ ≤ k * ‖dz (fderiv ℝ g (F y))‖} := by
    have b := (measurable_fderiv_apply_const ℝ g 1).comp mf
    have c := (measurable_fderiv_apply_const ℝ g I).comp mf
    simp only [Function.comp_def] at b c
    unfold dbar dz
    apply measurableSet_le <;> fun_prop
  have t : ∀ᵐ y ∂volume.restrict (g '' D),
      ‖dbar (fderiv ℝ g (F y))‖ ≤ k * ‖dz (fderiv ℝ g (F y))‖ := by
    rw [← push,ae_map_iff mg me]
    apply Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem op.measurableSet,ae_restrict_of_ae bd] with z hz hz'
    rw [show F (g z) = f (g z) from piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ hz),inv hz]
    exact hz' hz
  filter_upwards [(ae_restrict_iff' ms).mp t] with y hy h
  simpa only [F, piecewise_eq_of_mem _ _ _ h] using hy h

end Surface.Weyl
end
