/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.BersKernel
public import Mathlib.Analysis.Complex.SummableUniformlyOn

@[expose] public section
open Set Filter Topology MeasureTheory Metric Function
open scoped Manifold ContDiff ComplexConjugate ENNReal NNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace Teichmuller.Gardiner

/-- The inverse branches over an evenly covered planar region. The
index set need not be finite. Images are disjoint as subsets of the
covering plane. -/
structure InverseSheets (ι : Type) (U D : Set ℂ) where
  branch : ι → ℂ → ℂ
  open_base : IsOpen U
  hol : ∀ i, DifferentiableOn ℂ (branch i) U
  inj : ∀ i, InjOn (branch i) U
  maps : ∀ i, MapsTo (branch i) U D
  disjoint : Pairwise (fun i j => Disjoint (branch i '' U) (branch j '' U))

namespace InverseSheets
variable {ι : Type} [Countable ι] {U D : Set ℂ} (B : InverseSheets ι U D)

/-- A local Poincaré series, written as the trace of the quadratic
tensor on the inverse sheets. -/
def term (k : ℂ → ℂ) (i : ι) (z : ℂ) : ℂ :=
  k (B.branch i z) * deriv (B.branch i) z ^ 2

def trace (k : ℂ → ℂ) (z : ℂ) : ℂ := ∑' i, B.term k i z

def lifted (E : Set ℂ) : Set ℂ := ⋃ i, B.branch i '' E

theorem lifted_subset {E : Set ℂ} (hE : E ⊆ U) : B.lifted E ⊆ D :=
  iUnion_subset fun i => (B.maps i).image_subset.trans' (image_mono hE)

theorem image_open (i : ι) : IsOpen (B.branch i '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have h := (B.hol i).analyticAt (B.open_base.mem_nhds hz)
  have dn := Surface.SphereQuadratic.derivative_of_injective h (B.open_base.mem_nhds hz) (B.inj i)
  have d := h.hasStrictDerivAt
  have e := d.map_nhds_eq dn
  rw [← e]
  exact image_mem_map (B.open_base.mem_nhds hz)

private theorem det_complex (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖^2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.normSq_apply]

private theorem branch_deriv (i : ι) {z : ℂ} (hz : z ∈ U) :
    HasFDerivAt (B.branch i)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (B.branch i) z)).restrictScalars ℝ) z :=
  ((B.hol i).differentiableAt (B.open_base.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ

/-- The integral of the absolute value of a trace summand equals the
area integral on its sheet, with no boundedness requirement on the sheet. -/
theorem term_norm_integral (k : ℂ → ℂ) {E : Set ℂ} (mE : MeasurableSet E) (hE : E ⊆ U)
    (ik : IntegrableOn k D) (i : ι) :
    IntegrableOn (B.term k i) E ∧
    (∫ z in E, ‖B.term k i z‖) = ∫ w in B.branch i '' E, ‖k w‖ := by
  have de := fun (z : ℂ) (hz : z ∈ E) => (B.branch_deriv i (hE hz)).hasFDerivWithinAt (s := E)
  have inj := (B.inj i).mono hE
  let F := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv (B.branch i) z)).restrictScalars ℝ
  have int := ik.mono_set ((B.maps i).image_subset.trans' (image_mono hE))
  have int' : IntegrableOn (fun z => |(F z).det| • k (B.branch i z)) E :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume mE de inj k).mp int
  have eq (z : ℂ) : ‖|(F z).det| • k (B.branch i z)‖ = ‖B.term k i z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_abs,show (F z).det = _ from det_complex _,
      abs_of_nonneg (sq_nonneg _),term,norm_mul,norm_pow,mul_comm]
  have eq' : (fun z => |(F z).det| • ‖k (B.branch i z)‖) = fun z => ‖B.term k i z‖ := by
    funext z
    rw [smul_eq_mul,show (F z).det = _ from det_complex _,abs_of_nonneg (sq_nonneg _),term,norm_mul,norm_pow,mul_comm]
  have ms : AEStronglyMeasurable (B.term k i) (volume.restrict E) := by
    -- Obtain measurability via the nonvanishing derivative, dividing the
    -- change-of-variables integrand by its positive real Jacobian.
    have dcont : ContinuousOn (deriv (B.branch i)) U := fun z hz => ((B.hol i).analyticAt (B.open_base.mem_nhds hz)).deriv.continuousAt.continuousWithinAt
    have dm : AEStronglyMeasurable (deriv (B.branch i)) (volume.restrict E) :=
      ((dcont.mono hE).aemeasurable mE).aestronglyMeasurable
    let t (z : ℂ) := ((deriv (B.branch i) z)^2) / (‖deriv (B.branch i) z‖^2 : ℝ)
    have mt : AEStronglyMeasurable t (volume.restrict E) := by
      exact ((dm.aemeasurable.pow_const 2).div ((Complex.continuous_ofReal.comp (continuous_pow 2 |>.comp continuous_norm)).measurable.comp_aemeasurable dm.aemeasurable)).aestronglyMeasurable
    apply (mt.mul int'.aestronglyMeasurable).congr
    filter_upwards [ae_restrict_mem mE] with z hz
    have dz := Surface.SphereQuadratic.derivative_of_injective
      ((B.hol i).analyticAt (B.open_base.mem_nhds (hE hz))) (B.open_base.mem_nhds (hE hz)) (B.inj i)
    have nz : ((‖deriv (B.branch i) z‖^2 : ℝ):ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr dz)
    change t z * (|(F z).det| • k (B.branch i z)) = _
    rw [show (F z).det = _ from det_complex _,abs_of_nonneg (sq_nonneg _),Complex.real_smul]
    dsimp [t,term]
    field_simp
  refine ⟨(integrable_norm_iff ms).mp (int'.norm.congr (Eventually.of_forall eq)),?_⟩
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume mE de inj,eq']

theorem image_measurable {E : Set ℂ} (mE : MeasurableSet E) (hE : E ⊆ U) (i : ι) :
    MeasurableSet (B.branch i '' E) := by
  have df := fun (z : ℂ) (hz : z ∈ E) => (B.branch_deriv i (hE hz)).hasFDerivWithinAt (s := E)
  exact measurable_image_of_fderivWithin mE df ((B.inj i).mono hE)

theorem summable_term_norm (k : ℂ → ℂ) {E : Set ℂ} (mE : MeasurableSet E) (hE : E ⊆ U)
    (ik : IntegrableOn k D) :
    Summable (fun i => ∫ z in E, ‖B.term k i z‖) := by
  have d : Pairwise (fun i j => Disjoint (B.branch i '' E) (B.branch j '' E)) :=
    fun i j ne => (B.disjoint ne).mono (image_mono hE) (image_mono hE)
  have e : volume.restrict (B.lifted E) = Measure.sum (fun i => volume.restrict (B.branch i '' E)) :=
    Measure.restrict_iUnion d (fun i => B.image_measurable mE hE i)
  have int := ik.mono_set (B.lifted_subset hE)
  unfold IntegrableOn at int
  rw [e] at int
  exact int.summable_integral.congr (fun i => (B.term_norm_integral k mE hE ik i).2.symm)


/-- Absolute summability almost everywhere follows from the area estimate.
This lemma also supplies a dominating integrable function. -/
theorem summable_integrable_trace {F : ι → ℂ → ℂ} {ν : Measure ℂ}
    (hi : ∀ i, Integrable (F i) ν)
    (hs : Summable fun i => ∫ z, ‖F i z‖ ∂ν) :
    (∀ᵐ z ∂ν, Summable fun i => ‖F i z‖) ∧
    Integrable (fun z => ∑' i, F i z) ν := by
  have em (i : ι) : AEMeasurable (fun z => ‖F i z‖ₑ) ν := (hi i).aestronglyMeasurable.eNorm
  have ex (i : ι) : (∫⁻ z, ‖F i z‖ₑ ∂ν) = ENNReal.ofReal (∫ z, ‖F i z‖ ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi i).norm (Eventually.of_forall fun _ => norm_nonneg _)]
    simp [ofReal_norm]
  have lt : (∫⁻ z, ∑' i, ‖F i z‖ₑ ∂ν) < ⊤ := by
    rw [lintegral_tsum em]
    simp_rw [ex]
    have eq : (fun i => ENNReal.ofReal (∫ z, ‖F i z‖ ∂ν)) =
        fun i => ((Real.toNNReal (∫ z, ‖F i z‖ ∂ν) : ℝ≥0) : ℝ≥0∞) := rfl
    rw [eq,lt_top_iff_ne_top,ENNReal.tsum_coe_ne_top_iff_summable_coe]
    refine hs.congr fun i => ?_
    rw [Real.coe_toNNReal',max_eq_left (integral_nonneg fun _ => norm_nonneg _)]
  have ae : ∀ᵐ z ∂ν, Summable fun i => ‖F i z‖ := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum em) lt.ne] with z hz
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hz.ne
  have hm : AEStronglyMeasurable (fun z => ∑' i, F i z) ν :=
    AEStronglyMeasurable.tsum (fun i => (hi i).aestronglyMeasurable)
  refine ⟨ae,hm,?_⟩
  apply lt_of_le_of_lt (lintegral_mono_ae _) lt
  filter_upwards [ae] with z hz
  exact eNorm_tsum_le_tsum_eNorm

theorem trace_integrable (k : ℂ → ℂ) {E : Set ℂ} (mE : MeasurableSet E) (hE : E ⊆ U)
    (ik : IntegrableOn k D) :
    (∀ᵐ z ∂volume.restrict E, Summable fun i => ‖B.term k i z‖) ∧ IntegrableOn (B.trace k) E :=
  summable_integrable_trace
    (fun i => (B.term_norm_integral k mE hE ik i).1)
    (B.summable_term_norm k mE hE ik)

/-- The countable change-of-variables formula with a bounded Beltrami
multiplier on the base sheet. All interchanges use absolute integrability. -/
theorem trace_pairing (k : ℂ → ℂ) {E : Set ℂ} (mE : MeasurableSet E) (hE : E ⊆ U)
    (ik : IntegrableOn k D) (μ ν : Surface.Beltrami.Coeff)
    (compat : ∀ i, ∀ᵐ z ∂volume.restrict E,
      μ (B.branch i z) * (‖deriv (B.branch i) z‖^2 : ℝ) =
        ν z * deriv (B.branch i) z ^ 2) :
    (∫ z in E, ν z * B.trace k z) = ∫ w in B.lifted E, μ w * k w := by
  let G (i : ι) (z : ℂ) := ν z * B.term k i z
  have ii (i : ι) : IntegrableOn (G i) E :=
    ((B.term_norm_integral k mE hE ik i).1.mul_of_top_right ((Lp.memLp ν).restrict E)).congr
      (Eventually.of_forall fun z => rfl)
  have bk : Summable (fun i => ∫ z in E, ‖G i z‖) := by
    apply ((B.summable_term_norm k mE hE ik).mul_left ‖ν‖).of_nonneg_of_le
    · intro i
      exact integral_nonneg fun _ => norm_nonneg _
    · intro i
      rw [← integral_const_mul]
      apply integral_mono_ae (ii i).norm ((B.term_norm_integral k mE hE ik i).1.norm.const_mul _)
      filter_upwards [ae_restrict_of_ae (Surface.Beltrami.ae_bound ν)] with z hz
      change ‖ν z * B.term k i z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have sum (i : ι) : (∫ z in E, G i z) = ∫ w in B.branch i '' E, μ w * k w := by
    let F := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv (B.branch i) z)).restrictScalars ℝ
    have de : ∀ z ∈ E, HasFDerivWithinAt (B.branch i) (F z) E z :=
      fun z hz => (B.branch_deriv i (hE hz)).hasFDerivWithinAt
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume mE de ((B.inj i).mono hE)]
    apply integral_congr_ae
    filter_upwards [compat i] with z hz
    change ν z * (k (B.branch i z) * deriv (B.branch i) z ^ 2) =
      |(F z).det| • (μ (B.branch i z) * k (B.branch i z))
    rw [show (F z).det = _ from det_complex _,abs_of_nonneg (sq_nonneg _),Complex.real_smul]
    linear_combination - (k (B.branch i z)) * hz
  have ae := (B.trace_integrable k mE hE ik).1
  calc
    (∫ z in E, ν z * B.trace k z) = ∫ z in E, ∑' i, G i z := by
      apply integral_congr_ae
      filter_upwards [ae] with z hz
      exact (hz.of_norm.tsum_mul_left (ν z)).symm
    _ = ∑' i, ∫ z in E, G i z :=
      (integral_tsum_of_summable_integral_norm ii bk).symm
    _ = ∑' i, ∫ w in B.branch i '' E, μ w * k w := by simp only [sum]
    _ = ∫ w in B.lifted E, μ w * k w := by
      have d : Pairwise (fun i j => Disjoint (B.branch i '' E) (B.branch j '' E)) :=
        fun i j ne => (B.disjoint ne).mono (image_mono hE) (image_mono hE)
      apply (integral_iUnion (fun i => B.image_measurable mE hE i) d _).symm
      exact ((ik.mono_set (B.lifted_subset hE)).mul_of_top_right
        ((Lp.memLp μ).restrict _)).congr (Eventually.of_forall fun z => rfl)

end InverseSheets
end Teichmuller.Gardiner
end
