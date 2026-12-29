/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.LimitOscillation
public import Foundations.Quasiconformal.Weyl.SobolevApprox
public import Foundations.Quasiconformal.Weyl.WeylFactor
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
/-! # Sharp local energy under locally uniform limits

The lower semicontinuity proved using positive mollification is
combined with the area formula on the differentiability set of each
injective approximant. No convergence of their coefficients or
derivatives is required. -/
open Set Filter Topology MeasureTheory Metric Complex
open scoped ENNReal
noncomputable section
namespace Surface.Weyl
open Surface.Beltrami

def dirichlet (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖fderiv ℝ f z 1‖^2 + ‖fderiv ℝ f z I‖^2

theorem dirichlet_eq (f : ℂ → ℂ) (z : ℂ) :
    dirichlet f z = 2 * (‖dz (fderiv ℝ f z)‖^2 + ‖dbar (fderiv ℝ f z)‖^2) := by
  simp only [dirichlet,← normSq_eq_norm_sq]
  simp [dz,dbar,normSq_apply]
  ring

theorem dirichlet_integrableOn {D s : Set ℂ} {f : ℂ → ℂ}
    (op : IsOpen D) (hf : Admissible D f) (cp : IsCompact s) (sub : s ⊆ D) :
    IntegrableOn (dirichlet f) s :=
  ((square_iff (hf.memLp op cp sub norm_one).aestronglyMeasurable).mp
    (hf.memLp op cp sub norm_one)).add
  ((square_iff (hf.memLp op cp sub norm_I).aestronglyMeasurable).mp
    (hf.memLp op cp sub norm_I))

private theorem jac_det (L : ℂ →L[ℝ] ℂ) : L.det = jac L := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,coe_basisOneI,coe_basisOneI_repr,jac]
  ring

/-- The area upper estimate needs only the area formula on the a.e.
differentiability set; no null-set preservation is assumed here. -/
theorem jac_integral_le_area {D s : Set ℂ} {f : ℂ → ℂ}
    (op : IsOpen D) (hf : Admissible D f) (inj : InjOn f D)
    (cp : IsCompact s) (sub : s ⊆ D)
    (pos : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ f z)) :
    (∫ z in s, jac (fderiv ℝ f z)) ≤ volume.real (f '' s) := by
  let E := s ∩ {z | DifferentiableAt ℝ f z}
  have ed : E ⊆ s := inter_subset_left
  have me : MeasurableSet E := cp.measurableSet.inter (measurableSet_of_differentiableAt ℝ f)
  have eq : s =ᵐ[volume] E := by
    filter_upwards [hf.2.1] with z hz
    exact ⟨fun h => ⟨h,hz (sub h)⟩,fun h => h.1⟩
  have df : ∀ z ∈ E, HasFDerivWithinAt f (fderiv ℝ f z) E z :=
    fun z hz => (show DifferentiableAt ℝ f z from hz.2).hasFDerivAt.hasFDerivWithinAt
  have h := lintegral_abs_det_fderiv_eq_addHaar_image volume me df (inj.mono (ed.trans sub))
  have jp : ∀ᵐ z ∂volume.restrict s, 0 ≤ jac (fderiv ℝ f z) := by
    filter_upwards [ae_restrict_of_ae pos,ae_restrict_mem cp.measurableSet] with z hz hs
    exact hz (sub hs)
  have ji : IntegrableOn (fun z => jac (fderiv ℝ f z)) s :=
    (locallyIntegrableOn_iff op.isLocallyClosed).mp (hf.jac_integrable op) s sub cp
  have fin : volume (f '' s) ≠ ⊤ :=
    (cp.image_of_continuousOn (hf.1.mono sub)).measure_lt_top.ne
  rw [measureReal_def]
  refine (ENNReal.ofReal_le_iff_le_toReal fin).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal ji jp]
  have e : (∫⁻ z in s, ENNReal.ofReal (jac (fderiv ℝ f z))) ≤
      ∫⁻ z in s, ENNReal.ofReal |(fderiv ℝ f z).det| := by
    apply lintegral_mono
    intro z
    change ENNReal.ofReal (jac (fderiv ℝ f z)) ≤ ENNReal.ofReal |(fderiv ℝ f z).det|
    rw [jac_det]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  refine e.trans ?_
  rw [Measure.restrict_congr_set eq,h]
  exact measure_mono (image_mono ed)

/-- An exact pointwise Dirichlet inequality controls the integral by
the area of the image of a compact set. -/
theorem dirichlet_le_area {D s : Set ℂ} {f : ℂ → ℂ}
    (op : IsOpen D) (hf : Admissible D f) (inj : InjOn f D)
    (cp : IsCompact s) (sub : s ⊆ D) {C : ℝ} (cn : 0 ≤ C)
    (pos : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ f z))
    (bd : ∀ᵐ z : ℂ, z ∈ D → dirichlet f z ≤ C * jac (fderiv ℝ f z)) :
    (∫ z in s, dirichlet f z) ≤ C * volume.real (f '' s) := by
  have ji : IntegrableOn (fun z => jac (fderiv ℝ f z)) s :=
    (locallyIntegrableOn_iff op.isLocallyClosed).mp (hf.jac_integrable op) s sub cp
  calc
    _ ≤ ∫ z in s, C * jac (fderiv ℝ f z) := by
      apply integral_mono_ae (dirichlet_integrableOn op hf cp sub) (ji.const_mul C)
      filter_upwards [ae_restrict_of_ae bd,ae_restrict_mem cp.measurableSet] with z hz hs
      exact hz (sub hs)
    _ = C * ∫ z in s, jac (fderiv ℝ f z) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (jac_integral_le_area op hf inj cp sub pos) cn

/-- In terms of the coefficient bound k, the exact energy constant
is 2(1+k²)/(1−k²), for our convention using both real partials. -/
theorem dirichlet_of_ratio {f : ℂ → ℂ} {z : ℂ} {k : ℝ} (kn : 0 ≤ k) (kl : k < 1)
    (bd : ‖dbar (fderiv ℝ f z)‖ ≤ k * ‖dz (fderiv ℝ f z)‖) :
    dirichlet f z ≤ (2*(1+k^2)/(1-k^2)) * jac (fderiv ℝ f z) := by
  have hp : 0 < 1-k^2 := by nlinarith
  rw [dirichlet_eq,jac_eq,div_mul_eq_mul_div,le_div_iff₀ hp]
  have sq := pow_le_pow_left₀ (norm_nonneg _) bd 2
  rw [mul_pow] at sq
  nlinarith

/-- No distortion is lost in the integral inequality on a compact
set when passing to a locally uniform limit. The intermediate compact
neighborhood is shrunk in the image, not in the Beltrami norm. -/
theorem dirichlet_limit_compact {D s : Set ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (op : IsOpen D) (ag : Admissible D g)
    (lim : ∀ t : Set ℂ, IsCompact t → t ⊆ D → TendstoUniformlyOn F g atTop t)
    (af : ∀ n, Admissible D (F n)) (inj : ∀ n, InjOn (F n) D)
    {C : ℝ} (cn : 0 ≤ C)
    (estat : ∀ᶠ n in atTop, (∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ (F n) z)) ∧
      (∀ᵐ z : ℂ, z ∈ D → dirichlet (F n) z ≤ C * jac (fderiv ℝ (F n) z)))
    (cp : IsCompact s) (sub : s ⊆ D) :
    (∫ z in s, dirichlet g z) ≤ C * volume.real (g '' s) := by
  let A := g '' s
  have ca : IsCompact A := cp.image_of_continuousOn (ag.1.mono sub)
  have conv : Tendsto (fun ε : ℝ => C * volume.real (cthickening ε A)) (𝓝[>] 0)
      (𝓝 (C * volume.real A)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds ((ENNReal.tendsto_toReal ca.measure_lt_top.ne).comp
      (tendsto_measure_cthickening_of_isCompact ca))).const_mul C
  apply ge_of_tendsto conv
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  let U := D ∩ g ⁻¹' thickening (ε/2) A
  have oU : IsOpen U := ag.1.isOpen_inter_preimage op isOpen_thickening
  have su : s ⊆ U := fun z hz =>
    ⟨sub hz, self_subset_thickening (half_pos he) _ (mem_image_of_mem g hz)⟩
  obtain ⟨r,rp,inc⟩ := cp.exists_cthickening_subset_open oU su
  let K := cthickening r s
  have ck : IsCompact K := cp.cthickening
  have kd : K ⊆ D := inc.trans inter_subset_left
  have im : MapsTo g K (thickening (ε/2) A) := fun z hz => (inc hz).2
  have ev := eventually_mapsTo_of_uniformlyOn ck (ag.1.mono kd) isOpen_thickening im (lim K ck kd)
  apply Sobolev.energy_le_of_uniformOn op cp ck kd rp (Subset.refl _)
    (ag.sobolev op) ag.1 (fun n => (af n).sobolev op) (fun n => (af n).1) (lim K ck kd)
  filter_upwards [estat,ev] with n hn hi
  refine (dirichlet_le_area op (af n) (inj n) ck kd cn hn.1 hn.2).trans ?_
  apply mul_le_mul_of_nonneg_left _ cn
  refine measureReal_mono (hi.image_subset.trans ?_) (ca.cthickening.measure_lt_top.ne)
  exact (thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)

end Surface.Weyl
end
