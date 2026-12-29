/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.LocalStokes
public import Foundations.Quasiconformal.Weyl.WeylTest

@[expose] public section
/-! # Weak derivatives and local Sobolev regularity

For continuous, almost everywhere differentiable maps, the local bounds
on difference energy imply that the pointwise partial derivatives are
also weak derivatives in L² on each compact subdomain.
-/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Surface.Weyl

variable {D : Set ℂ} {u v : ℂ → ℂ} {a : ℂ}

private theorem global_parts (cu : Continuous u) (cv : Continuous v)
    (su : HasCompactSupport u) (sv : HasCompactSupport v)
    (du : ∀ᵐ z, DifferentiableAt ℝ u z) (dv : ∀ᵐ z, DifferentiableAt ℝ v z)
    (eu : Energy u) (ev : Energy v) (ha : ‖a‖ = 1) :
    (∫ z, u z * fderiv ℝ v z a) = -(∫ z, fderiv ℝ u z a * v z) := by
  have hu : MemLp u 2 (volume : Measure ℂ) := cu.memLp_of_hasCompactSupport su
  have hv : MemLp v 2 (volume : Measure ℂ) := cv.memLp_of_hasCompactSupport sv
  have hn : ‖-a‖ = 1 := (norm_neg _).trans ha
  have lim := tendsto_nhds_unique_of_eventuallyEq
    (ev.pair cv dv ha hu) (eu.pair cu du hn hv)
    (Eventually.of_forall (diff_parts hv hu a))
  simpa only [map_neg,neg_mul,mul_neg,integral_neg,mul_comm] using lim

/-- First-order integration by parts in a unit direction. The two integrability
assertions make the weak equation independent of the convention for the
integral of a nonintegrable function. -/
theorem Admissible.partial_parts (op : IsOpen D) (hu : Admissible D u)
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ 1 φ) (cp : HasCompactSupport φ)
    (sub : tsupport φ ⊆ D) (ha : ‖a‖ = 1) :
    IntegrableOn (fun z => u z * fderiv ℝ φ z a) D ∧
    IntegrableOn (fun z => fderiv ℝ u z a * φ z) D ∧
    (∫ z in D, u z * fderiv ℝ φ z a) = -(∫ z in D, fderiv ℝ u z a * φ z) := by
  obtain ⟨g,c,s,d,e,eq⟩ := hu.cutoff op cp.isCompact sub
  obtain ⟨c',d',e'⟩ := (Admissible.smooth op hφ).globalize op cp sub
  have eg : (fun z => u z * fderiv ℝ φ z a) = (fun z => g z * fderiv ℝ φ z a) := by
    funext z
    by_cases h : z ∈ tsupport φ
    · rw [(eq z h).self_of_nhds]
    · simp [(zero_off h).2]
  have ed : (fun z => fderiv ℝ u z a * φ z) = (fun z => fderiv ℝ g z a * φ z) := by
    funext z
    by_cases h : z ∈ tsupport φ
    · rw [(eq z h).fderiv_eq (𝕜 := ℝ)]
    · simp [(zero_off h).1]
  have hg : MemLp g 2 (volume : Measure ℂ) := c.memLp_of_hasCompactSupport s
  have ht : MemLp φ 2 (volume : Measure ℂ) := c'.memLp_of_hasCompactSupport cp
  rw [eg,ed]
  refine ⟨(hg.integrable_mul (e'.memLp c' d' ha)).integrableOn,
    ((e.memLp c d ha).integrable_mul ht).integrableOn,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact global_parts c c' s cp d d' e e' ha
  all_goals
    intro z hz
    have h : z ∉ tsupport φ := fun h => hz (sub h)
    simp [(zero_off h).1,(zero_off h).2]

theorem Admissible.ibp (op : IsOpen D) (hu : Admissible D u)
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ 1 φ) (cp : HasCompactSupport φ)
    (sub : tsupport φ ⊆ D) :
    (∫ z in D, u z * barD φ z) = - ∫ z in D, barD u z * φ z := by
  obtain ⟨x,x',ex⟩ := hu.partial_parts op φ hφ cp sub (norm_one (α := ℂ))
  obtain ⟨y,y',ey⟩ := hu.partial_parts op φ hφ cp sub Complex.norm_I
  simp_rw [barD,mul_add,add_mul, mul_left_comm (u _) Complex.I, mul_assoc Complex.I]
  rw [integral_add x (y.const_mul Complex.I),integral_add x' (y'.const_mul Complex.I),
    integral_const_mul,integral_const_mul,ex,ey]
  ring

end Surface.Weyl
end
