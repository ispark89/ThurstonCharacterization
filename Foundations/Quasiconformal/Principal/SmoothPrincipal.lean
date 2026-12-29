/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SmoothModel
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

theorem principalPlane_regular_C2 {μ : Coeff} {m : ℂ → ℂ}
    (dm : ContDiff ℝ 2 m) (cm : HasCompactSupport m) (rep : ⇑μ =ᵐ[volume] m)
    (small : ‖μ‖ < 1) (R : ℝ) (supp : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → μ z = 0) :
    IsHomeomorph (principalPlane (localizedDensity beurlingL2 R μ)) ∧
    ContDiff ℝ 1 (principalPlane (localizedDensity beurlingL2 R μ)) ∧
    ∀ z, let L := fderiv ℝ (principalPlane (localizedDensity beurlingL2 R μ)) z
         dbar L = m z * dz L ∧ dz L ≠ 0 ∧ ‖m z‖ ≤ ‖μ‖ := by
  have bd (z) : ‖m z‖ ≤ ‖μ‖ := by
    have ae : (fun x => min ‖m x‖ ‖μ‖) =ᵐ[volume] fun x => ‖m x‖ := by
      filter_upwards [rep,ae_bound μ] with x h b
      rw [← h,min_eq_left b]
    exact min_eq_left_iff.mp (congrFun (Measure.eq_of_ae_eq ae
      (dm.continuous.norm.min continuous_const) dm.continuous.norm) z)
  obtain ⟨g,cg,eq⟩ := smooth_model_regular dm cm bd small
  obtain ⟨θ,hθ,inst,contract⟩ := exists_beurlingLp_contraction ‖μ‖ small (norm_nonneg _)
  let f := localizedDensity beurlingL2 R μ
  let U := principalPlane f
  have h2 : ‖μ‖ * ‖beurlingL2‖ < 1 := by
    exact (mul_le_mul_of_nonneg_left beurlingL2_opNorm (norm_nonneg _)).trans_lt (by simpa using small)
  have hs := localizedDensity_support beurlingL2 R μ h2
  have hp := localizedDensity_two_memLp hθ R μ small contract
  have hpq := interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩
  have sob := principalPlane_sobolev hpq (interpQ_lt_two hθ) f hp R hs
  have cu : Continuous U := continuous_id.add (cauchyPotential_continuous hpq (interpQ_lt_two hθ) hp R hs)
  have fac := sob.factor isOpen_univ cu.continuousOn (Admissible.smooth isOpen_univ cg) g.injective.injOn
    (fun op _ => g.isOpenMap _ op) (w := U ∘ g.symm)
    (fun z _ => by change U (g.symm (g z)) = U z; rw [Homeomorph.symm_apply_apply]) (μ := ⇑μ) (by
      filter_upwards [ae_bound μ, rep,localizedDensity_eq_ae R μ small] with z b e v _
      rw [diskCoeff_eq_of_support R μ supp] at v
      refine ⟨b.trans_lt small,?_,by rw [e]; exact (eq z).1⟩
      calc
        _ = f z := by ring_nf; rw [I_sq]; ring
        _ = μ z * (1+beurlingL2 f z) := v
        _ = _ := by ring_nf; rw [I_sq]; ring)
  have d : Differentiable ℂ (U ∘ g.symm) := by
    intro w
    obtain ⟨z,rfl⟩ := g.surjective w
    exact fac z (mem_univ z)
  have hi : Integrable (⇑f) := memLp_one_iff_integrable.mp
    (memLp_of_diskSupport (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.memLp f) R hs)
  have hU : Tendsto U (cobounded ℂ) (cobounded ℂ) := principalMap_tendsto_infty hi R hs
  have hg : Tendsto g.symm (cobounded ℂ) (cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]; exact g.symm.toCocompactMap.cocompact_tendsto'
  obtain ⟨S,hS⟩ := principalMap_injOn_far hi R hs
  let K := g '' closedBall (0:ℂ) S
  have hK : IsCompact K := (isCompact_closedBall _ _).image g.continuous
  have inj : InjOn (U ∘ g.symm) Kᶜ := by
    intro x hx y hy e
    have out (z : ℂ) (hz : z ∈ Kᶜ) : g.symm z ∉ closedBall (0:ℂ) S :=
      fun h => hz ⟨g.symm z,h,g.apply_symm_apply z⟩
    apply g.symm.injective
    apply hS _ _ e
    · exact (lt_of_not_ge (fun h => out x hx (mem_closedBall_zero_iff.mpr h))).le
    · exact (lt_of_not_ge (fun h => out y hy (mem_closedBall_zero_iff.mpr h))).le
  obtain ⟨a,b,ha,h⟩ := entire_affine_of_proper_injOutside d (hU.comp hg) hK inj
  let G := (g.trans (Homeomorph.mulLeft₀ a ha)).trans (Homeomorph.addRight b)
  have he : U = ⇑G := by
    funext z
    have e := h (g z)
    change U (g.symm (g z)) = _ at e
    rw [g.symm_apply_apply] at e
    exact e
  change IsHomeomorph U ∧ ContDiff ℝ 1 U ∧ ∀ z, dbar (fderiv ℝ U z) = m z * dz (fderiv ℝ U z) ∧
    dz (fderiv ℝ U z) ≠ 0 ∧ ‖m z‖ ≤ ‖μ‖
  rw [he]
  refine ⟨G.isHomeomorph, (contDiff_const.mul cg).add contDiff_const,fun z => ?_⟩
  have de : fderiv ℝ G z = a • fderiv ℝ g z :=
    (((cg.differentiable one_ne_zero z).hasFDerivAt.const_mul a).add_const b).fderiv
  rw [de]
  have e (L : ℂ →L[ℝ] ℂ) : dz (a • L) = a * dz L ∧ dbar (a • L) = a * dbar L := by
    change (a * L 1 - I * (a * L I))/2 = a * ((L 1 - I * L I)/2) ∧
      (a * L 1 + I * (a * L I))/2 = a * ((L 1 + I * L I)/2)
    constructor <;> ring
  rw [(e _).1,(e _).2,(eq z).1]
  exact ⟨by ring,mul_ne_zero ha (eq z).2,bd z⟩

theorem principalPlane_homeomorph_C2 {μ : Coeff} {m : ℂ → ℂ}
    (dm : ContDiff ℝ 2 m) (cm : HasCompactSupport m) (rep : ⇑μ =ᵐ[volume] m)
    (small : ‖μ‖ < 1) (R : ℝ) (supp : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → μ z = 0) :
    IsHomeomorph (principalPlane (localizedDensity beurlingL2 R μ)) ∧
    ContDiff ℝ 1 (principalPlane (localizedDensity beurlingL2 R μ)) := by
  obtain ⟨h,c,_⟩ := principalPlane_regular_C2 dm cm rep small R supp
  exact ⟨h,c⟩

theorem principalPlane_homeomorph_smooth {μ : Coeff} {m : ℂ → ℂ}
    (dm : ContDiff ℝ ∞ m) (cm : HasCompactSupport m) (rep : ⇑μ =ᵐ[volume] m)
    (small : ‖μ‖ < 1) :
    ∃ R : ℝ, tsupport m ⊆ ball (0:ℂ) R ∧
      IsHomeomorph (principalPlane (localizedDensity beurlingL2 R μ)) := by
  obtain ⟨R,hR⟩ := cm.isCompact.isBounded.subset_ball (0:ℂ)
  refine ⟨R,hR,(principalPlane_homeomorph_C2 (dm.of_le (by simp)) cm rep small R ?_).1⟩
  filter_upwards [rep] with z e hz
  rw [e]
  exact image_eq_zero_of_notMem_tsupport (fun h => hz (hR h))
end Quasiconformal.AhlforsBers
end
