/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.Primitive
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

theorem proper_asymptotic {F : ℂ → ℂ} (d : Differentiable ℝ F)
    (t : Tendsto (fderiv ℝ F) (cobounded ℂ) (𝓝 (ContinuousLinearMap.id ℝ ℂ))) :
    Tendsto F (cobounded ℂ) (cobounded ℂ) := by
  obtain ⟨A,_,hA⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (t.eventually (ball_mem_nhds _ (show 0 < (1/2:ℝ) by norm_num)))
  let R := max 1 A
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn d.continuous.continuousOn
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_cobounded_le_norm R,eventually_cobounded_le_norm (2*(b+M)+R)] with z hz hb
  have p := hr.trans_le hz
  let x := (R/‖z‖) • z
  have hx : ‖x‖ = R := by
    unfold x; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr p),div_mul_cancel₀ _ p.ne']
  have hd : ‖z-x‖ = ‖z‖-R := by
    rw [show z-x = (1-R/‖z‖) • z by rw [sub_smul,one_smul],
      norm_smul, Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ((div_le_one p).mpr hz)),
      sub_mul,one_mul,div_mul_cancel₀ _ p.ne']
  have e := (convex_closedBall z (‖z‖-R)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := ContinuousLinearMap.id ℝ ℂ) (fun y _ => (d y).hasFDerivAt.hasFDerivWithinAt)
    (C := 1/2) (fun y hy => by
      rw [mem_closedBall,dist_eq_norm,norm_sub_rev] at hy
      have h := hA (show y ∈ {w : ℂ | A ≤ ‖w‖} from
        (le_max_right 1 A).trans (by change R ≤ ‖y‖; linarith [norm_sub_norm_le z y]))
      rw [dist_eq_norm] at h
      exact h.le)
    (show x ∈ closedBall z (‖z‖-R) by rw [mem_closedBall,dist_comm,dist_eq_norm,hd])
    (mem_closedBall_self (sub_nonneg.mpr hz))
  change ‖F z - F x - (z-x)‖ ≤ 1/2 * ‖z-x‖ at e
  rw [norm_sub_rev] at e
  change b ≤ ‖F z‖
  linarith [norm_sub_norm_le (z-x) (F z-F x),norm_sub_le (F z) (F x),
    hM x (by rw [mem_closedBall,dist_zero_right,hx])]

theorem global_inverse {F : ℂ → ℂ} (c : ContDiff ℝ 1 F)
    (inj : ∀ z, Injective (fderiv ℝ F z))
    (t : Tendsto (fderiv ℝ F) (cobounded ℂ) (𝓝 (ContinuousLinearMap.id ℝ ℂ))) :
    IsHomeomorph F := by
  have loc : IsLocalHomeomorph F := by
    intro z
    let L := (fderiv ℝ F z).toLinearMap
    let e := (LinearEquiv.ofBijective L ⟨inj z,LinearMap.surjective_of_injective (f := L) (inj z)⟩).toContinuousLinearEquiv
    have h : HasFDerivAt F (e : ℂ →L[ℝ] ℂ) z := (c.differentiable one_ne_zero z).hasFDerivAt
    have s := c.contDiffAt.hasStrictFDerivAt h one_ne_zero
    exact ⟨s.toOpenPartialHomeomorph F,s.mem_toOpenPartialHomeomorph_source,rfl⟩
  have tp := proper_asymptotic (c.differentiable one_ne_zero) t
  rw [Metric.cobounded_eq_cocompact] at tp
  obtain ⟨_,cl,cp⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp
    (isProperMap_iff_tendsto_cocompact.mpr ⟨c.continuous,tp⟩)
  have cov : IsCoveringMap F := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    exact cl.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ =>
      (cp y).finite (IsDiscrete.of_openPartialHomeomorph F Subset.rfl (fun z _ => by obtain ⟨e,h,k⟩ := loc z; exact ⟨e,h,k.symm⟩))) (fun z _ => loc z)
  obtain ⟨g,⟨g0,ge⟩,_⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id ℂ) (F 0) 0 rfl
  have gi : g ∘ F = id := cov.eq_of_comp_eq (g.continuous.comp c.continuous) continuous_id
    (funext fun z => congrFun ge (F z)) 0 g0
  exact ⟨c.continuous,loc.isOpenMap,(show LeftInverse g F from congrFun gi).injective,
    (show RightInverse g F from congrFun ge).surjective⟩
end Quasiconformal.AhlforsBers
end
