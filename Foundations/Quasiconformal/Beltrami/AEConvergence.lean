/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.AEFamily
public import Foundations.Quasiconformal.AhlforsBers.LocalizedMotion
@[expose] public section
open RiemannSurface.Cylinders
/-! # Stability of normalized solutions under bounded a.e. convergence -/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory Metric Bornology
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Beltrami
open Weyl

private theorem rigid (g : ℂ ≃ₜ ℂ) (d : Differentiable ℂ g)
    (z : g 0 = 0) (o : g 1 = 1) (x : ℂ) : g x = x := by
  let h := g.onePointCongr
  have dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h := by
    apply RiemannSurface.Cylinders.extend_regular (R := id) mdifferentiable_id (fun y => finite_singleton y)
      (Homeomorph.refl Y) h.continuous
    filter_upwards [(finite_singleton (∞ : Y)).eventually_cofinite_notMem] with p hp _
    obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
    have s (v : ℂ) : (v : Y) ∈ (chartAt ℂ ((0:ℂ):Y)).source := by
      rw [chart_coe,south_source]; exact OnePoint.coe_ne_infty _
    apply (inCharts (f := h) (p := ((0:ℂ):Y)) (q := ((0:ℂ):Y)) (s w) (s (g w))).mpr
    refine ⟨h.continuous.continuousAt,?_⟩
    rw [chart_coe,south_coe]
    rw [show (south ∘ h ∘ south.symm) = ⇑g by funext y; exact south_coe (g y)]
    exact d w
  exact OnePoint.coe_injective (fixes_three_infty dh rfl (OnePoint.coe_ne_infty (0:ℂ))
    (OnePoint.coe_ne_infty (1:ℂ)) (OnePoint.coe_injective.ne zero_ne_one)
    (congrArg OnePoint.some z) (congrArg OnePoint.some o) (x:Y))

private def rel (μ ν : Disk) := (planeSolution μ).symm.trans (planeSolution ν)
private def sg (μ ν : Disk) := (solution μ).val.symm.trans (solution ν).val

private theorem rel_eq (μ ν : Disk) : ⇑(rel μ ν) = relative μ ν := by
  funext x
  obtain ⟨z,rfl⟩ := (planeSolution μ).surjective x
  rw [show relative μ ν (planeSolution μ z) = planeSolution ν z from congrFun (relative_comp μ ν) z]
  simp [rel]

private theorem rel_control {μ ν : Disk} {K : ℝ}
    (d : Surface.FiniteType.RingQC K (solution μ).val) (e : Surface.FiniteType.RingQC K (solution ν).val) :
    Normalized (sg μ ν) ∧ SphereQuadratic.RingQC (K*K) (sg μ ν) := by
  have n (x : Y) (h : (solution μ).val x = x) (h' : (solution ν).val x = x) :
      sg μ ν x = x := by
    rw [sg,Homeomorph.trans_apply,(solution μ).val.symm_apply_eq.mpr h.symm,h']
  have a := normalized μ
  have b := normalized ν
  have p := (solution μ).property
  have q := (solution ν).property
  exact ⟨⟨n _ a.1 b.1,n _ a.2.1 b.2.1,n _ a.2.2 b.2.2⟩,
    SphereQuadratic.RingQC.ofFT ((d.inverse (Homeomorph.refl Y) positiveId.oriented p.oriented).trans e)
      ((Positive.of_marking p).symm.trans (Positive.of_marking q)).marking⟩

variable {a : ℕ → Disk} {μ : Disk} {k : ℝ}
private theorem bounded_ring (_kn : 0 ≤ k) (kl : k < 1) (ha : ∀ n, ‖(a n).val‖ ≤ k) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ n, Surface.FiniteType.RingQC K (solution (a n)).val) ∧ Surface.FiniteType.RingQC K (solution μ).val := by
  let l := max k ‖μ.val‖
  have lt : l < 1 := max_lt kl (mem_ball_zero_iff.mp μ.property)
  have q (b : Disk) (h : ‖b.val‖ ≤ l) : Surface.FiniteType.RingQC ((1+l)/(1-l)) (solution b).val := by
    refine (SphereQuadratic.RingQC.toFT (solution_dilatation b).1).mono ?_
    rw [div_le_div_iff₀ (sub_pos.mpr (h.trans_lt lt)) (sub_pos.mpr lt)]
    nlinarith
  have m := q μ (le_max_right _ _)
  exact ⟨_,m.1,fun n => q _ ((ha n).trans (le_max_left _ _)),m⟩

private theorem rel_fix (μ ν : Disk) : rel μ ν 0 = 0 ∧ rel μ ν 1 = 1 := by
  have f (a : Disk) : planeSolution a 0 = 0 ∧ planeSolution a 1 = 1 := by
    simp only [planeSolution_apply,affine,(normalized a).1,(normalized a).2.1,south_coe,and_self]
  constructor
  · rw [rel,Homeomorph.trans_apply,(planeSolution μ).symm_apply_eq.mpr (f μ).1.symm,(f ν).1]
  · rw [rel,Homeomorph.trans_apply,(planeSolution μ).symm_apply_eq.mpr (f μ).2.symm,(f ν).2]


open Quasiconformal.AhlforsBers

private theorem relative_apply_symm (μ ν : Disk) (z : ℂ) :
    relative μ ν z = planeSolution ν ((planeSolution μ).symm z) := by
  have e := congrFun (relative_comp μ ν) ((planeSolution μ).symm z)
  simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using e

/-- Identification of every limit in the compact motion closure.
It only uses vanishing relative distortion and the three anchors, not
any parameter regularity of the unrestricted MRMT family. -/
theorem planeSolution_tendsto_of_motionClosure (kn : 0 ≤ k) (kl : k < 1)
    (ha : ∀ n, ‖(a n).val‖ ≤ k)
    (hm : ∀ n, (planeSolution (a n)).toContinuousMap ∈ motionClosure kl)
    (conv : ∀ᵐ z : ℂ, Tendsto (fun n => (a n).val z) atTop (𝓝 (μ.val z))) :
    Tendsto (fun n => (planeSolution (a n)).toContinuousMap) atTop
      (𝓝 (planeSolution μ).toContinuousMap) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have hc := motionClosure_compact kn kl
  obtain ⟨v,hv,ms,hms,lim⟩ := hc.isSeqCompact (fun n => hm (ns n))
  let b (n : ℕ) := a (ns (ms n))
  have cb : ∀ᵐ z : ℂ, Tendsto (fun n => (b n).val z) atTop (𝓝 (μ.val z)) := by
    filter_upwards [conv] with z hz
    exact hz.comp (hns.comp hms.tendsto_atTop)
  obtain ⟨K,hK,qb,qμ⟩ := bounded_ring kn kl ha (μ := μ)
  have control (n : ℕ) := rel_control qμ (qb (ns (ms n)))
  obtain ⟨l,ln,ll,H⟩ := uniform_parameters (one_le_mul_of_one_le_of_one_le hK hK)
  choose β hb eβ using fun n => H (sg μ (b n)) (control n).1 (control n).2
  have hrel (n : ℕ) : relative μ (b n) = ⇑(planeSolution (β n)) := by
    funext z
    rw [planeSolution_apply,← eβ n]
    rfl
  have ad (n : ℕ) : Admissible univ (relative μ (b n)) := by
    rw [hrel]; exact plane_admissible _
  have inj (n : ℕ) : Function.Injective (relative μ (b n)) := by
    rw [hrel]; exact (planeSolution _).injective
  have bd (n : ℕ) : ∀ᵐ z : ℂ, ‖dbar (fderiv ℝ (relative μ (b n)) z)‖ ≤
      l * ‖dz (fderiv ℝ (relative μ (b n)) z)‖ := by
    rw [hrel]
    filter_upwards [(solves (β n)).2,ae_bound (β n).val] with z eq h
    have ee : dbar (fderiv ℝ (planeSolution (β n)) z) = (β n).val z * dz (fderiv ℝ (planeSolution (β n)) z) := eq.2
    rw [ee,norm_mul]
    exact mul_le_mul_of_nonneg_right (h.trans (hb n)) (norm_nonneg _)
  let w := ⇑v ∘ (planeSolution μ).symm
  have cw : Continuous w := v.continuous.comp (planeSolution μ).symm.continuous
  have pt (z : ℂ) : Tendsto (fun n => relative μ (b n) z) atTop (𝓝 (w z)) := by
    simp only [relative_apply_symm]
    exact (((continuous_id (X := C(ℂ,ℂ))).eval_const ((planeSolution μ).symm z)).continuousAt.tendsto.comp lim)
  have bounded (S : Set ℂ) (cs : IsCompact S) :
      ∃ B : Set ℂ, IsCompact B ∧ ∀ n, MapsTo (relative μ (b n)) S B := by
    let ev (p : C(ℂ,ℂ) × ℂ) := p.1 p.2
    let B := ev '' (motionClosure kl ×ˢ ((planeSolution μ).symm '' S))
    have cp : IsCompact B :=
      (hc.prod (cs.image (planeSolution μ).symm.continuous)).image (continuous_fst.eval continuous_snd)
    refine ⟨B,cp,fun n z hz => ?_⟩
    rw [relative_apply_symm]
    exact ⟨((planeSolution (b n)).toContinuousMap,(planeSolution μ).symm z),
      ⟨hm (ns (ms n)),⟨z,hz,rfl⟩⟩,rfl⟩
  have dw : Differentiable ℂ w := holomorphic_limit ln ll ad inj bd (relative_ratio cb) bounded cw pt
  have proper : Tendsto w (cobounded ℂ) (cobounded ℂ) :=
    (motionClosure_proper kn kl hv).comp (by
      rw [Metric.cobounded_eq_cocompact]
      exact (planeSolution μ).symm.toCocompactMap.cocompact_tendsto')
  have iw : Function.Injective w := (motionClosure_injective kn kl hv).comp (planeSolution μ).symm.injective
  obtain ⟨A,B,_,h⟩ := entire_affine_of_proper_injOutside dw proper
    (isCompact_empty (X := ℂ)) iw.injOn
  have anchor (n : ℕ) : relative μ (b n) 0 = 0 ∧ relative μ (b n) 1 = 1 := by
    rw [← rel_eq]; exact rel_fix _ _
  have e0 : w 0 = 0 := tendsto_nhds_unique (pt 0)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (anchor n).1.symm))
  have e1 : w 1 = 1 := tendsto_nhds_unique (pt 1)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (anchor n).2.symm))
  have hb0 : B = 0 := by simpa [e0] using (h 0).symm
  have ha1 : A = 1 := by simpa [e1,hb0] using (h 1).symm
  have eq : v = (planeSolution μ).toContinuousMap := by
    ext z
    have hz := h (planeSolution μ z)
    change v ((planeSolution μ).symm (planeSolution μ z)) = _ at hz
    rw [Homeomorph.symm_apply_apply,ha1,hb0,one_mul,add_zero] at hz
    exact hz
  refine ⟨ms,?_⟩
  rw [eq] at lim
  exact lim.congr (fun n => rfl)

set_option maxHeartbeats 1000000 in
/-- Compactly supported cutoffs of an arbitrary coefficient converge to its
actual normalized MRMT solution in the compact-open plane topology. -/
theorem cutoff_solution_tendsto (μ : Disk) {k : ℝ} (kp : 0 < k) (kl : k < 1)
    (hm : ‖μ.val‖ ≤ k) :
    Tendsto (fun n : ℕ => (planeSolution (cutoffDisk n μ)).toContinuousMap) atTop
      (𝓝 (planeSolution μ).toContinuousMap) := by
  apply planeSolution_tendsto_of_motionClosure kp.le kl
    (fun n => (diskCoeff_norm n μ.val).trans hm)
    (fun n => subset_closure (cutoff_mem_motionRange kp kl n μ hm))
  exact diskCoeff_tendsto_ae μ.val

theorem planeSolution_mem_motionClosure (μ : Disk) {k : ℝ} (kp : 0 < k) (kl : k < 1)
    (hm : ‖μ.val‖ ≤ k) : (planeSolution μ).toContinuousMap ∈ motionClosure kl :=
  isClosed_closure.mem_of_tendsto (cutoff_solution_tendsto μ kp kl hm)
    (Eventually.of_forall fun n => subset_closure (cutoff_mem_motionRange kp kl n μ hm))

/-- Uniformly bounded almost-everywhere convergence of Beltrami
coefficients implies compact-open convergence of normalized solutions. -/
theorem planeSolution_tendsto_ae (kn : 0 ≤ k) (kl : k < 1)
    (ha : ∀ n, ‖(a n).val‖ ≤ k)
    (conv : ∀ᵐ z : ℂ, Tendsto (fun n => (a n).val z) atTop (𝓝 (μ.val z))) :
    Tendsto (fun n => (planeSolution (a n)).toContinuousMap) atTop
      (𝓝 (planeSolution μ).toContinuousMap) := by
  let r := (1+k)/2
  have rp : 0 < r := by dsimp [r]; linarith
  have rl : r < 1 := by dsimp [r]; linarith
  have le : k ≤ r := by dsimp [r]; linarith
  exact planeSolution_tendsto_of_motionClosure rp.le rl
    (fun n => (ha n).trans le) (fun n => planeSolution_mem_motionClosure (a n) rp rl ((ha n).trans le)) conv


end Surface.Beltrami
end
