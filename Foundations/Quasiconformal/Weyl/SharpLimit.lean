/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.LimitEnergy
public import Foundations.Quasiconformal.Rings.SharpPlanar
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
/-! # Sharp distortion stability in planar charts

Use inner regularity to test the compact-set energy inequality on
a compact subset of any proposed positive-measure violation set.
On that subset the exact area formula is available because the limit
is differentiable there. Thus no extra constant is incurred. -/
open Set Filter Topology MeasureTheory Metric Complex
open scoped ENNReal
noncomputable section
namespace Surface.Weyl
open Surface.Beltrami Quasiconformal.Rings

theorem dirichlet_measurable (g : ℂ → ℂ) : Measurable (dirichlet g) := by
  unfold dirichlet
  exact (((measurable_fderiv_apply_const ℝ g 1).norm.pow_const 2).add
    ((measurable_fderiv_apply_const ℝ g I).norm.pow_const 2))

theorem jacobian_measurable (g : ℂ → ℂ) : Measurable (fun z => jac (fderiv ℝ g z)) := by
  unfold jac
  fun_prop

/-- An energy estimate on every compact set forces the exact pointwise
inequality a.e. for an admissible open embedding. The absolute
Jacobian allows this step to be independent of orientation. -/
theorem dirichlet_ae_of_compact_bound {D : Set ℂ} {g : ℂ → ℂ}
    (op : IsOpen D) (ag : Admissible D g) (ig : InjOn g D)
    {C : ℝ} (bound : ∀ s : Set ℂ, IsCompact s → s ⊆ D →
      (∫ z in s, dirichlet g z) ≤ C * volume.real (g '' s)) :
    ∀ᵐ z : ℂ, z ∈ D → dirichlet g z ≤ C * |jac (fderiv ℝ g z)| := by
  let B := D ∩ {z | DifferentiableAt ℝ g z} ∩ {z | C * |jac (fderiv ℝ g z)| < dirichlet g z}
  have mb : MeasurableSet B := (op.measurableSet.inter (measurableSet_of_differentiableAt ℝ g)).inter
    (measurableSet_lt ((continuous_abs.measurable.comp (jacobian_measurable g)).const_mul C) (dirichlet_measurable g))
  have zero : volume B = 0 := by
    by_contra h
    obtain ⟨s,sB,cp,sp⟩ := mb.exists_lt_isCompact (μ := volume) (pos_iff_ne_zero.mpr h)
    have sd : s ⊆ D := fun z hz => (sB hz).1.1
    have df : ∀ z ∈ s, HasFDerivWithinAt g (fderiv ℝ g z) s z :=
      fun z hz => (show DifferentiableAt ℝ g z from (sB hz).1.2).hasFDerivAt.hasFDerivWithinAt
    have ji : IntegrableOn (fun z => |jac (fderiv ℝ g z)|) s :=
      ((locallyIntegrableOn_iff op.isLocallyClosed).mp (ag.jac_integrable op) s sd cp).abs
    have cji := ji.const_mul C
    have ei := dirichlet_integrableOn op ag cp sd
    have area : volume.real (g '' s) = ∫ z in s, |jac (fderiv ℝ g z)| := by
      have e := lintegral_abs_det_fderiv_eq_addHaar_image volume cp.measurableSet df (ig.mono sd)
      have det (L : ℂ →L[ℝ] ℂ) : L.det = jac L := by
        rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply,coe_basisOneI,coe_basisOneI_repr,jac]
        ring
      simp_rw [det] at e
      rw [measureReal_def,← e,← ofReal_integral_eq_lintegral_ofReal ji
        (Eventually.of_forall fun _ => abs_nonneg _),ENNReal.toReal_ofReal]
      exact integral_nonneg fun _ => abs_nonneg _
    let e := fun z => dirichlet g z - C*|jac (fderiv ℝ g z)|
    have ep : ∀ z ∈ s, 0 < e z := fun z hz => sub_pos.mpr (sB hz).2
    have ne : (volume.restrict s) (Function.support e) ≠ 0 := by
      have le : volume s ≤ (volume.restrict s) (Function.support e) := by
        rw [← Measure.restrict_apply_self]
        exact measure_mono (fun z hz => ne_of_gt (ep z hz))
      exact ne_of_gt (sp.trans_le le)
    have pos : 0 < ∫ z in s, e z :=
      (integral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem cp.measurableSet).mono
        fun z hz => (ep z hz).le) (ei.sub cji)).mpr (pos_iff_ne_zero.mpr ne)
    have hn := bound s cp sd
    rw [area] at hn
    change 0 < ∫ z in s, dirichlet g z - C*|jac (fderiv ℝ g z)| at pos
    rw [integral_sub ei cji,integral_const_mul] at pos
    linarith
  have ev : ∀ᵐ z : ℂ, z ∉ B := by
    rw [ae_iff]
    rw [show {a | ¬ a ∉ B} = B from by ext a; simp]
    exact zero
  filter_upwards [ev,ag.2.1] with z hz d zd
  exact le_of_not_gt fun h => hz ⟨⟨zd,d zd⟩,h⟩

/-- Recover the exact ratio bound from the Dirichlet inequality at
a point of nonnegative Jacobian. -/
theorem ratio_of_dirichlet {g : ℂ → ℂ} {z : ℂ} {k : ℝ}
    (kn : 0 ≤ k) (kl : k < 1) (jp : 0 ≤ jac (fderiv ℝ g z))
    (bd : dirichlet g z ≤ (2*(1+k^2)/(1-k^2)) * |jac (fderiv ℝ g z)|) :
    ‖dbar (fderiv ℝ g z)‖ ≤ k * ‖dz (fderiv ℝ g z)‖ := by
  have den : 0 < 1-k^2 := by nlinarith
  rw [abs_of_nonneg jp,dirichlet_eq,jac_eq,div_mul_eq_mul_div,le_div_iff₀ den] at bd
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg kn (norm_nonneg _))).mp
  rw [mul_pow]
  nlinarith

/-- Sharp distortion stability on an arbitrary planar coordinate domain.
The homeomorphic limit is not required to be ring QC or Sobolev in the
hypotheses. Its orientation can be provided separately. -/
theorem sharp_bound_of_ring_limit {D : Set ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (op : IsOpen D) (cg : ContinuousOn g D) (ig : InjOn g D)
    (og : ∀ {U : Set ℂ}, IsOpen U → U ⊆ D → IsOpen (g '' U))
    (lim : ∀ s : Set ℂ, IsCompact s → s ⊆ D → TendstoUniformlyOn F g atTop s)
    {K : ℝ} (one : 1 ≤ K)
    (q : ∀ n, RingOn K D (F n) ∧ ContinuousOn (F n) D ∧ InjOn (F n) D ∧
      (∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ (F n) z)))
    (pos : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ g z)) :
    Admissible D g ∧
      ∀ᵐ z : ℂ, z ∈ D → ‖dbar (fderiv ℝ g z)‖ ≤ (K-1)/(K+1) * ‖dz (fderiv ℝ g z)‖ := by
  let k := (K-1)/(K+1)
  have kp : 0 < K+1 := by linarith
  have kn : 0 ≤ k := div_nonneg (sub_nonneg.mpr one) kp.le
  have kl : k < 1 := (div_lt_iff₀ kp).mpr (by linarith)
  let C := 2*(1+k^2)/(1-k^2)
  have cn : 0 ≤ C := by unfold C; exact div_nonneg (by positivity) (by nlinarith)
  have af (n : ℕ) := (q n).1.admissible op (q n).2.1 (q n).2.2.1
  have ag := admissible_of_ring_limit op cg ig og lim one
    (Eventually.of_forall fun n => ⟨(q n).1,(q n).2.1,(q n).2.2.1⟩)
  have est (n : ℕ) : ∀ᵐ z : ℂ, z ∈ D → dirichlet (F n) z ≤ C * jac (fderiv ℝ (F n) z) := by
    filter_upwards [(af n).2.1,(q n).2.2.2] with z dz jp zd
    exact dirichlet_of_ratio kn kl ((q n).1.sharp_ratio op (q n).2.1 (q n).2.2.1 z zd (dz zd) (jp zd))
  have bound := dirichlet_ae_of_compact_bound op ag ig (fun s cp sub =>
    dirichlet_limit_compact op ag lim af (fun n => (q n).2.2.1) cn
      (Eventually.of_forall fun n => ⟨(q n).2.2.2,est n⟩) cp sub)
  refine ⟨ag,?_⟩
  filter_upwards [bound,pos] with z hz jp zd
  exact ratio_of_dirichlet kn kl (jp zd) (hz zd)

end Surface.Weyl
end
