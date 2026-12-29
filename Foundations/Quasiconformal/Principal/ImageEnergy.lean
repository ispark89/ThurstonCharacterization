/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.PrincipalHomeomorph
public import Foundations.Quasiconformal.Weyl.LimitOscillation

@[expose] public section
/-! Oscillation directly from analytic distortion. We integrate the horizontal
energy of the smooth image of the original cylinder, without uniformizing it. -/
open RiemannSurface.Cylinders Surface Surface.FiniteType Quasiconformal.Rings
open Set MeasureTheory Complex Metric Surface.Weyl
open scoped Manifold ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers.ImageEnergy

theorem normalize (A : Cylinder (∅ : Set ℂ)) :
    ∃ B : Cylinder (∅ : Set ℂ), B.c = 1 ∧ B.h = A.modulus ∧ B.region = A.region := by
  obtain ⟨u,du,im,emb⟩ := unit_param A
  let B : Cylinder (∅ : Set ℂ) := {
    h := A.modulus
    c := 1
    hpos := div_pos A.hpos A.cpos
    cpos := zero_lt_one
    g := u
    hol := du
    avoids := fun _ _ => notMem_empty _
    embedded := fun z hz w hw => by simpa using emb z hz w hw }
  exact ⟨B,rfl,rfl,im⟩

private def rect (m : ℝ) : Set ℂ :=
  measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ Ioo (-(m/2)) (m/2))

private theorem rect_meas (m : ℝ) : MeasurableSet (rect m) :=
  (measurableSet_Ico.prod measurableSet_Ioo).preimage measurableEquivRealProd.measurable

private theorem rect_mem {m : ℝ} {z : ℂ} (hz : z ∈ rect m) : z ∈ strip m :=
  abs_lt.mpr hz.2

private theorem strip_open (m : ℝ) : IsOpen (strip m) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

private theorem det_complex (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, normSq_apply]

variable (B : Cylinder (∅ : Set ℂ)) (hc : B.c = 1)
include hc

private theorem rect_inj : InjOn B.g (rect B.h) := by
  intro z hz w hw h
  obtain ⟨k,he⟩ := (B.embedded _ (rect_mem hz) _ (rect_mem hw)).mp h
  rw [hc,ofReal_one,mul_one] at he
  have eq : z.re = w.re + k := by rw [he, add_re, intCast_re]
  have hz1 : z.re ∈ Ico (0:ℝ) 1 := hz.1
  have hw1 : w.re ∈ Ico (0:ℝ) 1 := hw.1
  exact Complex.ext ((Int.fract_eq_self.mpr hz1).symm.trans
    (by rw [eq, Int.fract_add_intCast, Int.fract_eq_self.mpr hw1])) (by simp [he])


variable (g : ℂ ≃ₜ ℂ) (cg : ContDiff ℝ 1 g)
include cg

private def speed (B : Cylinder (∅ : Set ℂ)) (g : ℂ ≃ₜ ℂ) (z : ℂ) :=
  fderiv ℝ g (B.g z) (deriv B.g z)

private theorem horizontal {d y : ℝ} (hd : 0 ≤ d) (hy : |y| < B.h/2)
    (span : ∃ a b : ℝ, d ≤ 2 * dist (g (B.g (a + y * I))) (g (B.g (b + y * I)))) :
    ENNReal.ofReal ((d/4)^2) ≤ ∫⁻ x in Ico (0:ℝ) 1,
      ENNReal.ofReal (‖speed B g (x + y * I)‖ ^ 2) := by
  let p : ℝ → ℂ := fun x => x + y * I
  let v : ℝ → ℂ := fun x => speed B g (p x)
  have hp (x : ℝ) : p x ∈ strip B.h := by
    simp [p, strip,hy]
  have diff := mdifferentiableOn_iff_differentiableOn.mp B.hol
  have da (x : ℝ) : HasDerivAt (g ∘ B.g ∘ p) (v x) x := by
    have z := (diff.differentiableAt ((strip_open _).mem_nhds (hp x))).hasDerivAt
    have a : HasDerivAt (fun z : ℂ => z + y * I) 1 x := (hasDerivAt_id' _).add_const _
    have t := z.comp (x:ℂ) a
    rw [mul_one] at t
    exact (cg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x t.comp_ofReal
  have cv : Continuous v := by
    have dc := (diff.deriv (strip_open _)).continuousOn
    have cp : Continuous p := by unfold p; fun_prop
    exact ((cg.continuous_fderiv one_ne_zero).comp
      (diff.continuousOn.comp_continuous cp hp)).clm_apply (dc.comp_continuous cp hp)
  have vi := cv.intervalIntegrable (0:ℝ) 1 (μ := volume)
  have length (a : ℝ) :
      dist (g (B.g (p a))) (g (B.g (p 0))) ≤ ∫ x in (0:ℝ)..1, ‖v x‖ := by
    have e : g (B.g (p a)) = g (B.g (p (Int.fract a))) := by
      apply congrArg g
      apply (B.embedded _ (hp _) _ (hp _)).mpr
      refine ⟨⌊a⌋,?_⟩
      dsimp only [p]
      rw [hc, ofReal_one, mul_one, add_right_comm]
      have h := congrArg (fun x : ℝ => (x : ℂ)) (Int.fract_add_floor a)
      push_cast at h
      exact congrArg (fun x : ℂ => x + y * I) h.symm
    rw [e,dist_eq_norm]
    change ‖(g ∘ B.g ∘ p) (Int.fract a) - (g ∘ B.g ∘ p) 0‖ ≤ _
    have int := cv.intervalIntegrable (0:ℝ) (Int.fract a) (μ := volume)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => da x) int]
    exact (intervalIntegral.norm_integral_le_integral_norm (Int.fract_nonneg _)).trans
      (intervalIntegral.integral_mono_interval le_rfl (Int.fract_nonneg _)
        (Int.fract_lt_one a).le (Filter.Eventually.of_forall fun _ => norm_nonneg _) vi.norm)
  obtain ⟨a,b,hab⟩ := span
  have lower : d/4 ≤ ∫ x in (0:ℝ)..1, ‖v x‖ := by
    have tri := dist_triangle_right (g (B.g (p a))) (g (B.g (p b))) (g (B.g (p 0)))
    change d ≤ 2 * dist (g (B.g (p a))) (g (B.g (p b))) at hab
    linarith [length a,length b]
  have sq : Continuous (fun x => ‖v x‖ ^ 2) := cv.norm.pow _
  have si := sq.intervalIntegrable (0:ℝ) 1 (μ := volume)
  have le := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1 by norm_num)
    (vi.norm.const_mul (2*(d/4))) (si.add intervalIntegrable_const)
    (fun x _ => show 2*(d/4) * ‖v x‖ ≤ ‖v x‖ ^ 2 + (d/4)^2 by
      nlinarith [sq_nonneg (‖v x‖-d/4)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add si intervalIntegrable_const,
    intervalIntegral.integral_const] at le
  norm_num at le
  have low : (d/4)^2 ≤ ∫ x in (0:ℝ)..1, ‖v x‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left lower hd]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc] at low
  have si' : IntegrableOn (fun x => ‖v x‖ ^ 2) (Ico 0 1) :=
    (sq.integrableOn_Icc).mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal si'
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal low

private theorem area_lower {d : ℝ} (hd : 0 ≤ d)
    (span : ∀ y : ℝ, |y| < B.h/2 → ∃ a b : ℝ,
      d ≤ 2 * dist (g (B.g (a + y * I))) (g (B.g (b + y * I)))) :
    ENNReal.ofReal ((d/4)^2 * B.h) ≤ ∫⁻ z in rect B.h, ENNReal.ofReal (‖speed B g z‖ ^ 2) := by
  let E : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖speed B g z‖ ^ 2)
  have vp := volume_preserving_equiv_real_prod.symm measurableEquivRealProd
  let M (z : ℂ) := ENNReal.ofReal (‖fderiv ℝ (g ∘ B.g) z 1‖^2)
  have eq' (z : ℂ) (hz : z ∈ rect B.h) : M z = E z := by
    have a := (mdifferentiableOn_iff_differentiableOn.mp B.hol).differentiableAt
      ((strip_open _).mem_nhds (rect_mem hz))
    have h := (cg.differentiable one_ne_zero _).hasFDerivAt.comp z
      (a.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    unfold M E speed
    rw [h.fderiv]
    change ENNReal.ofReal (‖fderiv ℝ g (B.g z) (1 * deriv B.g z)‖^2) = _
    rw [one_mul]
  have eq : M =ᵐ[volume.restrict (rect B.h)] E :=
    (ae_restrict_mem (rect_meas B.h)).mono eq'
  have mm : Measurable M := ((measurable_fderiv_apply_const ℝ (g ∘ B.g) 1).norm.pow_const _).ennreal_ofReal
  have area := vp.setLIntegral_comp_preimage (rect_meas B.h) mm
  rw [← lintegral_congr_ae eq]
  rw [← area]
  change _ ≤ ∫⁻ z in Ico (0:ℝ) 1 ×ˢ Ioo (-(B.h/2)) (B.h/2),
    M (measurableEquivRealProd.symm z) ∂(volume.prod volume)
  rw [setLIntegral_prod_symm (fun z => M (measurableEquivRealProd.symm z))
    (mm.comp vp.measurable).aemeasurable]
  calc
    _ = ∫⁻ _y in Ioo (-(B.h/2)) (B.h/2), ENNReal.ofReal ((d/4)^2) := by
      rw [setLIntegral_const,Real.volume_Ioo,show B.h/2 - -(B.h/2) = B.h by ring,
        ENNReal.ofReal_mul (sq_nonneg _)]
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro y hy
      have e (x : ℝ) : measurableEquivRealProd.symm (x,y) = x + y * I := by
        apply Complex.ext <;> simp
      refine (horizontal B hc g cg hd (abs_lt.mpr hy) (span y (abs_lt.mpr hy))).trans ?_
      apply setLIntegral_mono' measurableSet_Ico
      intro x hx
      have m : measurableEquivRealProd.symm (x,y) ∈ rect B.h := by
        unfold rect; rw [mem_preimage,MeasurableEquiv.apply_symm_apply]; exact ⟨hx,hy⟩
      rw [eq' _ m,e]


omit hc cg in
private theorem jac_det (L : ℂ →L[ℝ] ℂ) : L.det = jac L := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,coe_basisOneI,coe_basisOneI_repr,jac]
  ring

theorem area_bound {K : ℝ} (kp : 0 < K)
    (est : ∀ z, ‖fderiv ℝ g z‖^2 ≤ K * jac (fderiv ℝ g z))
    {d : ℝ} (hd : 0 ≤ d) (span : ∀ y : ℝ, |y| < B.h/2 → ∃ a b : ℝ,
      d ≤ 2 * dist (g (B.g (a + y * I))) (g (B.g (b + y * I)))) :
    ENNReal.ofReal ((d/4)^2 * B.h) ≤ ENNReal.ofReal K * volume (g '' B.region) := by
  let D (z : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (deriv B.g z)).restrictScalars ℝ
  let L (z : ℂ) := (fderiv ℝ g (B.g z)).comp (D z)
  have df (z) (hz : z ∈ rect B.h) : HasFDerivWithinAt (g ∘ B.g) (L z) (rect B.h) z := by
    have a := (mdifferentiableOn_iff_differentiableOn.mp B.hol).differentiableAt
      ((strip_open _).mem_nhds (rect_mem hz))
    exact ((cg.differentiable one_ne_zero _).hasFDerivAt.comp z
      (a.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).hasFDerivWithinAt
  have ar := lintegral_abs_det_fderiv_eq_addHaar_image volume (rect_meas B.h) df
    (g.injective.comp_injOn (rect_inj B hc))
  have inc : (g ∘ B.g) '' rect B.h ⊆ g '' B.region := by
    rw [image_comp]; exact image_mono (image_mono (fun _ h => rect_mem h))
  apply (area_lower B hc g cg hd span).trans
  refine le_trans ?_ (mul_le_mul_right (measure_mono inc) (ENNReal.ofReal K))
  rw [← ar,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_mul kp.le]
  apply ENNReal.ofReal_le_ofReal
  have det : (L z).det = (fderiv ℝ g (B.g z)).det * ‖deriv B.g z‖^2 := by
    rw [← det_complex (deriv B.g z)]
    exact LinearMap.det_comp _ _
  rw [det,abs_mul,abs_sq,jac_det]
  unfold speed
  apply (pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ g (B.g z)).le_opNorm _) 2).trans
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((est _).trans (mul_le_mul_of_nonneg_left (le_abs_self _) kp.le))
    (sq_nonneg _)
end Quasiconformal.AhlforsBers.ImageEnergy
end
