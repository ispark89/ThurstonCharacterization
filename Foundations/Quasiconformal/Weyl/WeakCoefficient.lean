/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.SobolevPlane
public import Foundations.Quasiconformal.MRMTDefinitions

@[expose] public section
/-! # A Beltrami coefficient from the weak distortion inequality -/
open MeasureTheory Complex Set Filter
namespace Surface.Weyl

private theorem weak_measurable {D : Set ℂ} {g : ℂ → ℂ}
    (op : IsOpen D) (hg : LocalL2 D g) : AEMeasurable g (volume.restrict D) := by
  have h : LocallyIntegrableOn g D := by
    apply (locallyIntegrableOn_iff op.isLocallyClosed).mpr
    intro s sub cp
    have : IsFiniteMeasure (volume.restrict s) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact cp.measure_lt_top⟩
    exact (hg s cp sub).integrable (by norm_num)
  exact h.aestronglyMeasurable.aemeasurable

/-- Take the ratio of the weak Wirtinger derivatives where the denominator
is nonzero. At its zeros the distortion inequality forces the numerator
to vanish as well, so the zero extension solves the same equation. -/
theorem Sobolev.ratio {D : Set ℂ} {f X Y : ℂ → ℂ} (op : IsOpen D)
    (hf : Sobolev D f X Y) {k : ℝ} (hk : 0 ≤ k) (hlt : k < 1)
    (bd : ∀ᵐ z : ℂ, z ∈ D → ‖(X z + I * Y z)/2‖ ≤ k * ‖(X z - I * Y z)/2‖) :
    ∃ μ : Beltrami.Disk, ‖μ.val‖ ≤ k ∧
      ∀ᵐ z, z ∈ D → μ.val z = ((X z + I * Y z)/2) / ((X z - I * Y z)/2) := by
  let A (z : ℂ) := (X z + I * Y z)/2
  let B (z : ℂ) := (X z - I * Y z)/2
  let q := D.indicator (fun z => A z / B z)
  have hx := weak_measurable op hf.dx
  have hy := (weak_measurable op hf.dy).const_mul I
  have mq : AEMeasurable q volume :=
    (aemeasurable_indicator_iff op.measurableSet).mpr
      (((hx.add hy).div_const 2).div ((hx.sub hy).div_const 2))
  have bq : ∀ᵐ z, ‖q z‖ ≤ k := by
    filter_upwards [bd] with z h
    by_cases hz : z ∈ D
    · rw [show q z = A z / B z from indicator_of_mem hz _,norm_div]
      by_cases ez : B z = 0
      · simpa [ez] using hk
      exact (div_le_iff₀ (norm_pos_iff.mpr ez)).mpr (h hz)
    · simpa [q,hz] using hk
  have lp : MemLp q ⊤ volume := memLp_top_of_bound mq.aestronglyMeasurable k bq
  have hn : ‖lp.toLp q‖ ≤ k := by
    apply Lp.norm_le_of_ae_bound_top hk
    filter_upwards [lp.coeFn_toLp,bq] with z hz h using hz.symm ▸ h
  refine ⟨⟨lp.toLp q,mem_ball_zero_iff.mpr (hn.trans_lt hlt)⟩,hn,?_⟩
  filter_upwards [lp.coeFn_toLp] with z eq hz
  exact eq.trans (indicator_of_mem hz _)

theorem Sobolev.coefficient {D : Set ℂ} {f X Y : ℂ → ℂ} (op : IsOpen D)
    (hf : Sobolev D f X Y) {k : ℝ} (hk : 0 ≤ k) (hlt : k < 1)
    (bd : ∀ᵐ z : ℂ, z ∈ D → ‖(X z + I * Y z)/2‖ ≤ k * ‖(X z - I * Y z)/2‖) :
    ∃ μ : Beltrami.Disk, ‖μ.val‖ ≤ k ∧
      ∀ᵐ z, z ∈ D → (X z + I * Y z)/2 = μ.val z * ((X z - I * Y z)/2) := by
  let A (z : ℂ) := (X z + I * Y z)/2
  let B (z : ℂ) := (X z - I * Y z)/2
  obtain ⟨μ,hμ,r⟩ := hf.ratio op hk hlt bd
  refine ⟨μ,hμ,?_⟩
  filter_upwards [r,bd] with z eq h hz
  change A z = μ.val z * B z
  rw [eq hz]
  change A z = A z / B z * B z
  by_cases ez : B z = 0
  · have e : ‖A z‖ ≤ k * ‖B z‖ := h hz
    rw [ez,norm_zero,mul_zero] at e
    rw [ez,mul_zero]
    exact norm_le_zero_iff.mp e
  exact (div_mul_cancel₀ _ ez).symm

end Surface.Weyl
