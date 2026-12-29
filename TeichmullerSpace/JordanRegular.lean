/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Approximation by a map with finitely many zeros

Extend v − 1 by Tietze and cut off outside a compact set. Smooth the result
and choose a regular value near −1. Its fiber is compact by the cutoff and
discrete by the inverse function theorem. No smoothness of the compact set
or of the given map on it is required.
-/

open Topology Set MeasureTheory Metric
namespace Thurston.Jordan

/-- A nonzero regular value of a compactly supported C¹ map has finite fiber. -/
theorem finite_regular_fiber {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    {a : ℂ} (ha : a ≠ 0) (hr : ∀ x, g x = a → (fderiv ℝ g x).det ≠ 0) :
    (g ⁻¹' {a}).Finite := by
  have hk : IsCompact (g ⁻¹' {a}) :=
    hc.isCompact_preimage hg.continuous isClosed_singleton ha.symm
  apply hk.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  let e := (fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero (hr x hx)
  have hd : HasStrictFDerivAt g (e : ℂ →L[ℝ] ℂ) x := by
    unfold e
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hg.hasStrictFDerivAt one_ne_zero
  let u := hd.toOpenPartialHomeomorph g
  have ux : x ∈ u.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨u.source, u.open_source, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨ux, hx⟩)⟩
  intro y hy
  exact u.injOn hy.1 ux ((show g y = a from hy.2).trans (show g x = a from hx).symm)

/-- Sard's lemma in equal dimensions gives a small perturbation avoiding
all critical values. -/
theorem nearby_regular_value {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (b : ℂ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ a : ℂ, ‖a - b‖ < δ ∧ ∀ x, g x = a → (fderiv ℝ g x).det ≠ 0 := by
  let E := {x : ℂ | (fderiv ℝ g x).det = 0}
  let μ : Measure ℂ := Measure.addHaar
  have hnull : μ (g '' E) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fderiv ℝ g) (fun x _ =>
        ((hg.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt) (fun _ h => h)
  have hn : ¬ ball b δ ⊆ g '' E := by
    intro h
    exact (measure_ball_pos μ b hδ).ne' ((measure_mono h).trans_eq hnull |>.antisymm bot_le)
  obtain ⟨a, ha, he⟩ := Set.not_subset.mp hn
  exact ⟨a, by rwa [← dist_eq_norm, ← mem_ball], fun x hx h => he ⟨x, h, hx⟩⟩

/-- Approximation of an arbitrary continuous complex-valued function on
a compact set by a global C¹ map with finitely many zeros. -/
theorem finite_zeros_approx_eps {C : Set ℂ} (hc : IsCompact C) (v : C → ℂ)
    (hv : Continuous v) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, ContDiff ℝ 1 f ∧ (f ⁻¹' {0}).Finite ∧ ∀ x : C, ‖f x - v x‖ < ε := by
  obtain ⟨u, hu⟩ := ContinuousMap.exists_restrict_eq hc.isClosed
    (⟨fun x => v x - 1, hv.sub continuous_const⟩ : ContinuousMap C ℂ)
  obtain ⟨φ, hφ, _, Hφ, _⟩ := exists_continuous_one_zero_of_isCompact hc isClosed_empty
    (Set.disjoint_empty _)
  let w : ℂ → ℂ := fun x => φ x • u x
  have cw : Continuous w := φ.continuous.smul u.continuous
  have kw : HasCompactSupport w := Hφ.smul_right (f' := (u : ℂ → ℂ))
  have eq (x : C) : w x = v x - 1 := by
    change φ x • u x = _
    rw [show φ x = 1 from hφ x.property, one_smul]
    exact congrArg (fun t : ContinuousMap C ℂ => t x) hu
  have hp : 0 < ε / 2 := half_pos hε
  obtain ⟨g, hg, hgw, hs⟩ := cw.exists_contDiff_approx 1
    (ε := fun _ => ε / 2) continuous_const (fun _ => hp)
  have kg : HasCompactSupport g := by
    apply HasCompactSupport.intro' kw.isCompact kw.isCompact.isClosed
    exact fun x hx => by_contra fun hn => hx (subset_tsupport w (hs hn))
  have dg : ContDiff ℝ 1 g := hg
  obtain ⟨a, ha, hr⟩ := nearby_regular_value dg (-1) (lt_min hp (show (0 : ℝ) < 1 from zero_lt_one))
  have ne : a ≠ 0 := by
    intro h
    have t := ha.trans_le (min_le_right _ _)
    simp [h] at t
  refine ⟨fun x => g x - a, dg.sub contDiff_const, ?_, ?_⟩
  · apply (finite_regular_fiber dg kg ne hr).subset
    exact fun x hx => sub_eq_zero.mp hx
  · intro x
    have ht := hgw x
    rw [eq, dist_eq_norm] at ht
    rw [show g x - a - v x = (g x - (v x - 1)) - (a - -1) by abel]
    apply lt_of_le_of_lt (norm_sub_le _ _)
    exact (add_lt_add ht (ha.trans_le (min_le_left _ _))).trans_eq (add_halves _)

/-- A circle-valued function on a compact plane set admits a global
approximation with finitely many zeros and error strictly less than one. -/
theorem finite_zeros_approx {C : Set ℂ} (hc : IsCompact C) (v : C → ℂ) (hv : Continuous v)
    (_hn : ∀ x, ‖v x‖ = 1) :
    ∃ f : ℂ → ℂ, Continuous f ∧ (f ⁻¹' {0}).Finite ∧ ∀ x : C, ‖f x - v x‖ < 1 := by
  obtain ⟨f, h, hf, he⟩ := finite_zeros_approx_eps hc v hv zero_lt_one
  exact ⟨f, h.continuous, hf, he⟩

end Thurston.Jordan
