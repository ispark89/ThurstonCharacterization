/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.RegularizedLimit
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
/-! # L² approximation by the normalized mass kernel

Use the Haar translation isometries and a probability measure with
density A₁/π. Jensen and Fubini control the mean squared error by
the average of the squared errors of translations. -/
open MeasureTheory Set Filter Topology Metric Complex
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

theorem planeLp_norm_sq_integral (f : PlaneLp 2) :
    ‖f‖^2 = ∫ z : ℂ, ‖f z‖^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def]
  have eq : (fun z : ℂ => inner ℂ (f z) (f z)) = fun z => ((‖f z‖^2 : ℝ) : ℂ) := by
    funext z
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [eq,integral_complex_ofReal]
  rfl

def translateL2 (h : ℂ) : PlaneLp 2 →ₗᵢ[ℂ] PlaneLp 2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z => z+h)
    (measurePreserving_add_right (volume : Measure ℂ) h)

theorem translateL2_ae (h : ℂ) (f : PlaneLp 2) :
    translateL2 h f =ᵐ[volume] fun z => f (z+h) :=
  Lp.coeFn_compMeasurePreserving f _

theorem translateL2_norm_diff (h : ℂ) (f : PlaneLp 2) :
    ‖translateL2 h f-f‖^2 = ∫ z : ℂ, ‖f (z+h)-f z‖^2 := by
  rw [planeLp_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [translateL2_ae h f,Lp.coeFn_sub (translateL2 h f) f] with z hz hs
  rw [hs]
  change ‖translateL2 h f z-f z‖^2 = _
  rw [hz]

private theorem compact_translate_tendsto {g : ℂ → ℂ} (gc : Continuous g)
    (gs : HasCompactSupport g) :
    Tendsto (fun h : ℂ => ∫ z : ℂ, ‖g (z+h)-g z‖^2) (𝓝 0) (𝓝 0) := by
  obtain ⟨R,hR⟩ : ∃ R : ℝ, tsupport g ⊆ closedBall 0 R :=
    gs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M,hM⟩ : ∃ M : ℝ, ∀ z : ℂ, ‖g z‖ ≤ M :=
    gs.exists_bound_of_continuous gc
  have hm : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  have zero (z : ℂ) (hz : z ∉ closedBall (0:ℂ) R) : g z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hR h))
  have lim : Tendsto (fun h : ℂ => ∫ z : ℂ, ‖g (z+h)-g z‖^2) (𝓝 0)
      (𝓝 (∫ z : ℂ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      ((closedBall (0:ℂ) (R+1)).indicator (fun _ => (2*M)^2))
    · exact Eventually.of_forall fun h => by fun_prop
    · filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with h hh
      have hh' : ‖h‖ < 1 := by simpa [mem_ball_zero_iff] using hh
      exact Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hz : z ∈ closedBall (0:ℂ) (R+1)
        · rw [indicator_of_mem hz]
          apply pow_le_pow_left₀ (norm_nonneg _)
          linarith [norm_sub_le (g (z+h)) (g z),hM (z+h),hM z]
        · rw [indicator_of_notMem hz]
          have hng : z ∉ closedBall (0:ℂ) R := fun h => hz (closedBall_subset_closedBall (by linarith) h)
          have hng' : z+h ∉ closedBall (0:ℂ) R := by
            intro mem
            apply hz
            rw [mem_closedBall_zero_iff] at mem ⊢
            linarith [norm_sub_norm_le z (z+h), show ‖z-(z+h)‖ = ‖h‖ by simp]
          simp [zero z hng,zero _ hng']
    · exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    · exact Eventually.of_forall fun z => by
        have c : ContinuousAt (fun h : ℂ => ‖g (z+h)-g z‖^2) 0 := by fun_prop
        simpa using c.tendsto
  simpa using lim

theorem translateL2_tendsto (f : PlaneLp 2) :
    Tendsto (fun h : ℂ => translateL2 h f) (𝓝 0) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,gs,hclose,gc,gm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ∞) (ε := ENNReal.ofReal (ε/4)) (by positivity)
  let G : PlaneLp 2 := gm.toLp g
  have near : dist f G ≤ ε/4 := by
    rw [dist_edist, ← Lp.toLp_coeFn f (Lp.memLp f),Lp.edist_toLp_toLp]
    exact (ENNReal.toReal_mono (by finiteness) hclose).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have lim := compact_translate_tendsto gc gs
  have gl : Tendsto (fun h : ℂ => ‖translateL2 h G-G‖^2) (𝓝 0) (𝓝 0) := by
    apply lim.congr
    intro h
    rw [translateL2_norm_diff]
    apply integral_congr_ae
    have ea := gm.coeFn_toLp
    have eb := (measurePreserving_add_right (volume : Measure ℂ) h).quasiMeasurePreserving.ae_eq_comp ea
    filter_upwards [ea,eb] with z hz hz'
    change G z = g z at hz
    change G (z+h) = g (z+h) at hz'
    rw [hz,hz']
  filter_upwards [(tendsto_order.1 gl).2 ((ε/2)^2) (by positivity)] with h hh
  have a : dist (translateL2 h G) G < ε/2 := by
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (translateL2 h G-G)]
  calc
    dist (translateL2 h f) f ≤ dist (translateL2 h f) (translateL2 h G) + dist (translateL2 h G) f := dist_triangle _ _ _
    _ ≤ dist f G + (dist (translateL2 h G) G + dist G f) := by
      rw [(translateL2 h).isometry.dist_eq]
      gcongr
      exact dist_triangle _ _ _
    _ < ε := by rw [dist_comm G f]; linarith

/-- The unit-scale normalized mass kernel is a probability measure. -/
def massProbability : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (massReg 1 z / Real.pi))

theorem massProbability_density_measurable :
    Measurable (fun z : ℂ => ENNReal.ofReal (massReg 1 z / Real.pi)) := by
  unfold massReg regDen
  fun_prop

instance : IsProbabilityMeasure massProbability := by
  constructor
  rw [massProbability,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hI : Integrable (fun z : ℂ => massReg 1 z / Real.pi) :=
    (massReg_integrable one_pos).div_const _
  have hInt : (∫ z : ℂ, massReg 1 z / Real.pi) = 1 := by
    rw [integral_div,massReg_integral one_pos,div_self Real.pi_ne_zero]
  have h := integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun z : ℂ => div_nonneg (massReg_nonneg one_pos z) Real.pi_pos.le)
    hI.aestronglyMeasurable
  have hfinite : (∫⁻ z : ℂ, ENNReal.ofReal (massReg 1 z / Real.pi)) ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z : ℂ =>
      div_nonneg (massReg_nonneg one_pos z) Real.pi_pos.le)).mp hI.hasFiniteIntegral).ne
  rw [← ENNReal.ofReal_toReal hfinite,← h,hInt,ENNReal.ofReal_one]

/-- The dimension-two scaling is kept explicit, so the mass convention
is the one already proved in RegularizedLimit. -/
def massAverage (r : ℝ) (f : PlaneLp 2) (w : ℂ) : ℂ :=
  ∫ z, f (r • z+w) ∂massProbability

theorem massAverage_eq {r : ℝ} (hr : 0 < r) (f : PlaneLp 2) (w : ℂ) :
    (Real.pi:ℂ) * massAverage r f w =
      ∫ z : ℂ, (massReg (r^2) (z-w) : ℂ) * f z := by
  unfold massAverage massProbability
  rw [integral_withDensity_eq_integral_toReal_smul massProbability_density_measurable
    (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (massReg_nonneg one_pos _) Real.pi_pos.le),
    Complex.real_smul,Complex.ofReal_div,div_eq_mul_inv]
  have e : (fun z : ℂ => (↑(massReg 1 z) * (Real.pi:ℂ)⁻¹) * f (r • z+w)) =
      fun z => (Real.pi:ℂ)⁻¹ * ((massReg 1 z : ℂ) * f (r • z+w)) := by funext z; ring
  change (Real.pi:ℂ) * (∫ z : ℂ, ((massReg 1 z : ℂ) * (Real.pi:ℂ)⁻¹) * f (r • z+w)) = _
  rw [e, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Real.pi_ne_zero),one_mul]
  let H (z : ℂ) := (massReg (r^2) (z-w) : ℂ) * f z
  have ht := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z => H (z+w)) r (hR := hr.le)
  rw [Complex.finrank_real_complex, integral_add_right_eq_self] at ht
  have e' : (fun z : ℂ => H (r • z+w)) = fun z => ((r^2)⁻¹ : ℝ) • ((massReg 1 z : ℂ) * f (r • z+w)) := by
    funext z
    have hs := massReg_scale hr z
    have hs' : massReg (r^2) (r • z) = (r^2)⁻¹ * massReg 1 z := by
      rw [← hs]
      field_simp
    change (massReg (r^2) (r • z+w-w) : ℂ) * f (r • z+w) = _
    rw [add_sub_cancel_right,hs']
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring
  rw [e',integral_smul,Complex.real_smul,Complex.real_smul] at ht
  exact mul_left_cancel₀ (by exact_mod_cast (by positivity : (r^2)⁻¹ ≠ 0)) ht

private theorem massAverage_sq_error_prod (r : ℝ) (f : PlaneLp 2) :
    Integrable (fun x : ℂ × ℂ => ‖f (r • x.2+x.1)-f x.1‖^2)
      ((volume : Measure ℂ).prod massProbability) := by
  let F (x : ℂ × ℂ) := ‖f (r • x.2+x.1)-f x.1‖^2
  have m : Measurable F := by
    unfold F
    exact (((Lp.stronglyMeasurable f).measurable.comp (measurable_snd.const_smul r |>.add measurable_fst)).sub
      ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)).norm.pow_const 2
  have each (z : ℂ) : Integrable (fun w : ℂ => F (w,z)) := by
    have i := ((Lp.memLp f).comp_measurePreserving (measurePreserving_add_left (volume : Measure ℂ) (r • z))).sub (Lp.memLp f)
    exact i.integrable_norm_pow (by norm_num)
  have b (z : ℂ) : (∫ w : ℂ, ‖F (w,z)‖) ≤ (2*‖f‖)^2 := by
    simp only [F, Real.norm_of_nonneg (sq_nonneg _),add_comm (r • z)]
    rw [← translateL2_norm_diff]
    apply pow_le_pow_left₀ (norm_nonneg _)
    linarith [norm_sub_le (translateL2 (r • z) f) f,
      (translateL2 (r • z)).norm_map f]
  apply (integrable_prod_iff' m.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall each,?_⟩
  apply (integrable_const ((2*‖f‖)^2)).mono' m.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact b z

theorem massAverage_measurable (r : ℝ) (f : PlaneLp 2) : Measurable (massAverage r f) := by
  unfold massAverage
  exact ((Lp.stronglyMeasurable f).measurable.comp
    (measurable_snd.const_smul r |>.add measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable

/-- Jensen's inequality applied to the translation average of the error. -/
theorem massAverage_error_bound (r : ℝ) (f : PlaneLp 2) :
    Integrable (fun w : ℂ => ‖massAverage r f w-f w‖^2) ∧
    (∫ w : ℂ, ‖massAverage r f w-f w‖^2) ≤
      ∫ z, ‖translateL2 (r • z) f-f‖^2 ∂massProbability := by
  let F (p : ℂ × ℂ) := ‖f (r • p.2+p.1)-f p.1‖^2
  have big : Integrable F ((volume : Measure ℂ).prod massProbability) := massAverage_sq_error_prod r f
  have near : ∀ᵐ w : ℂ, ‖massAverage r f w-f w‖^2 ≤ ∫ z, F (w,z) ∂massProbability := by
    filter_upwards [big.prod_right_ae] with w hw
    let d (z : ℂ) := f (r • z+w)-f w
    have dm : Measurable d := by
      unfold d
      exact ((Lp.stronglyMeasurable f).measurable.comp (measurable_id.const_smul r |>.add measurable_const)).sub measurable_const
    have dp : MemLp d 2 massProbability := (memLp_two_iff_integrable_sq_norm dm.aestronglyMeasurable).mpr hw
    have di : Integrable d massProbability := dp.integrable (by norm_num)
    have fi : Integrable (fun z => f (r • z+w)) massProbability := by
      exact (di.add (integrable_const (f w))).congr (Eventually.of_forall fun z => by simp [d])
    have eq : massAverage r f w-f w = ∫ z, d z ∂massProbability := by
      rw [massAverage]
      symm
      rw [show d = fun z => f (r • z+w)-f w from rfl,integral_sub fi (integrable_const _)]
      simp
    rw [eq]
    calc
      _ ≤ (∫ z, ‖d z‖ ∂massProbability)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
      _ ≤ _ := by
        apply (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (by fun_prop) isClosed_Ici
          (Eventually.of_forall fun z => norm_nonneg (d z)) di.norm hw
  have mi : AEStronglyMeasurable (fun w : ℂ => ‖massAverage r f w-f w‖^2) volume :=
    ((massAverage_measurable r f).sub (Lp.stronglyMeasurable f).measurable).norm.pow_const 2 |>.aestronglyMeasurable
  have int := big.integral_prod_left.mono' mi (near.mono fun w h => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h)
  refine ⟨int,?_⟩
  calc
    _ ≤ ∫ w : ℂ, ∫ z, F (w,z) ∂massProbability := integral_mono_ae int big.integral_prod_left near
    _ = ∫ z, (∫ w : ℂ, F (w,z)) ∂massProbability := integral_integral_swap big
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change (∫ w : ℂ, F (w,z)) = ‖translateL2 (r • z) f-f‖^2
        rw [translateL2_norm_diff]
        simp only [F,add_comm (r • z)]

theorem massAverage_error_sq_tendsto (f : PlaneLp 2) :
    Tendsto (fun r : ℝ => ∫ w : ℂ, ‖massAverage r f w-f w‖^2) (𝓝 0) (𝓝 0) := by
  have lim : Tendsto (fun r : ℝ => ∫ z, ‖translateL2 (r • z) f-f‖^2 ∂massProbability)
      (𝓝 0) (𝓝 (∫ z : ℂ, (0:ℝ) ∂massProbability)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2*‖f‖)^2)
    · exact Eventually.of_forall fun r => by
        simp_rw [translateL2_norm_diff]
        have m : Measurable (fun p : ℂ × ℂ => ‖f (p.2+p.1)-f p.1‖^2) :=
          (((Lp.stronglyMeasurable f).measurable.comp (measurable_snd.add measurable_fst)).sub
            ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)).norm.pow_const 2
        have m' : Measurable (fun z : ℂ => ∫ w : ℂ, ‖f (z+w)-f w‖^2) :=
          m.stronglyMeasurable.integral_prod_left'.measurable
        exact (m'.comp (measurable_id.const_smul r)).aestronglyMeasurable.congr
          (Eventually.of_forall fun z => by
            change (∫ w : ℂ, ‖f (r • z+w)-f w‖^2) = _
            simp only [add_comm (r • z)])
    · exact Eventually.of_forall fun r => Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _)
        linarith [norm_sub_le (translateL2 (r • z) f) f,(translateL2 (r • z)).norm_map f]
    · exact integrable_const _
    · exact Eventually.of_forall fun z => by
        have t : Tendsto (fun r : ℝ => r • z) (𝓝 0) (𝓝 0) := by
          have c : ContinuousAt (fun r : ℝ => r • z) 0 := by fun_prop
          simpa using c.tendsto
        simpa using (((translateL2_tendsto f).comp t).sub (tendsto_const_nhds (x := f))).norm.pow 2
  have lim' : Tendsto (fun r : ℝ => ∫ z, ‖translateL2 (r • z) f-f‖^2 ∂massProbability) (𝓝 0) (𝓝 0) := by simpa using lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim'
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun r => (massAverage_error_bound r f).2)

theorem massAverage_memLp (r : ℝ) (f : PlaneLp 2) : MemLp (massAverage r f) 2 volume := by
  have i : MemLp (fun w : ℂ => massAverage r f w-f w) 2 volume :=
    (memLp_two_iff_integrable_sq_norm ((massAverage_measurable r f).sub (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable).mpr
      (massAverage_error_bound r f).1
  exact (memLp_congr_ae (Eventually.of_forall fun w => by
    change massAverage r f w - f w + f w = massAverage r f w
    simp)).mp (i.add (Lp.memLp f))

def massAverageL2 (r : ℝ) (f : PlaneLp 2) : PlaneLp 2 :=
  (massAverage_memLp r f).toLp _

theorem massAverageL2_tendsto (f : PlaneLp 2) :
    Tendsto (fun r : ℝ => massAverageL2 r f) (𝓝 0) (𝓝 f) := by
  have eq (r : ℝ) : ‖massAverageL2 r f-f‖^2 = ∫ w : ℂ, ‖massAverage r f w-f w‖^2 := by
    rw [planeLp_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [(massAverage_memLp r f).coeFn_toLp,Lp.coeFn_sub (massAverageL2 r f) f] with w hw he
    rw [he]
    change ‖massAverageL2 r f w-f w‖^2 = _
    rw [show massAverageL2 r f w = massAverage r f w from hw]
  have lim := massAverage_error_sq_tendsto f
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_order.1 lim).2 (ε^2) (sq_pos_of_pos hε)] with r hr
  rw [← eq] at hr
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (massAverageL2 r f-f)]

theorem massAverage_tendstoInMeasure (f : PlaneLp 2) :
    TendstoInMeasure volume (fun r : ℝ => massAverage r f) (𝓝[>] 0) f := by
  apply (tendstoInMeasure_of_tendsto_Lp ((massAverageL2_tendsto f).mono_left nhdsWithin_le_nhds)).congr
  · intro r
    exact (massAverage_memLp r f).coeFn_toLp
  · rfl

end Quasiconformal.AhlforsBers
end
