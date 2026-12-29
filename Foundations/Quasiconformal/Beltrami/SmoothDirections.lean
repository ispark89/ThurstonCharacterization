/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.BeltramiCoeff
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Thurston.Sphere OnePoint Manifold ContDiff

noncomputable section

namespace Surface.Beltrami

open SphereQuadratic

/-- Smooth compactly supported affine representatives vanishing near the
specified points. Compact support takes care of the point at infinity. -/
def SmoothAway (E : Set Y) (μ : Coeff) : Prop :=
  ∃ v : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v ∧ HasCompactSupport v ∧
    (∀ z : ℂ, (z : Y) ∈ E → ∀ᶠ w in 𝓝 z, v w = 0) ∧ ⇑μ =ᵐ[volume] v

/-- A smooth differential supported away from a finite set of target values
has smooth pullback. We exclude critical values, the image of infinity, infinity
and the arbitrary value assigned by the affine chart at its missing point. -/
theorem smooth_pull {R : Y → Y} (r : RationalOnSphere R) (fin : ∀ w, (R ⁻¹' {w}).Finite) :
    ∃ E : Set Y, E.Finite ∧ ∀ μ : Coeff, SmoothAway E μ → SmoothAway ∅ (pull r fin μ) := by
  let bad := {z : ℂ | ¬ localDeriv R ↑z ≠ 0}
  have hb : bad.Finite := eventually_cofinite.mp (cofinite_deriv_ne r fin)
  let E : Set Y := insert OnePoint.infty (insert (R OnePoint.infty)
    (insert ((south OnePoint.infty : ℂ) : Y) ((fun z : ℂ => R ↑z) '' bad)))
  refine ⟨E, (((hb.image _).insert _).insert _).insert _, ?_⟩
  rintro μ ⟨v, smooth, cp, away, hv⟩
  have zero (p : Y) (hp : p ∈ E) : ∀ᶠ y in 𝓝 p, v (south y) = 0 := by
    by_cases hinf : p = OnePoint.infty
    · subst p
      rw [OnePoint.nhds_infty_eq, eventually_sup, eventually_map, eventually_pure]
      refine ⟨?_, (away _ (by simp [E])).self_of_nhds⟩
      filter_upwards [hasCompactSupport_iff_eventuallyEq.mp cp] with z hz
      rw [south_coe]
      exact hz
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hinf
    have hs : (z : Y) ∈ south.source := by rw [south_source]; exact hinf
    have hvz : ∀ᶠ w in 𝓝 (south ↑z), v w = 0 := by
      rw [south_coe]
      exact away z hp
    exact (south.continuousAt hs).tendsto.eventually hvz
  have vanish (x : Y) (hx : R x ∈ E) : ∀ᶠ y in 𝓝 x, v (south (R y)) = 0 :=
    r.1.continuousAt.tendsto.eventually (zero _ hx)
  refine ⟨beltramiPull R v, ?_, ?_, by simp, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : R ↑z ∈ E
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [OnePoint.continuous_coe.continuousAt.tendsto.eventually
        (vanish ↑z hz)] with w hw
      change v (affine R w) = 0 at hw
      simp [beltramiPull, hw]
    have hp : R ↑z ≠ OnePoint.infty := fun h => hz (by simp [h, E])
    have hd : localDeriv R ↑z ≠ 0 := fun h =>
      hz (Or.inr (Or.inr (Or.inr ⟨z, fun hn => hn h, rfl⟩)))
    have a : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (affine R) z :=
      (affine_analytic r.mdifferentiable z hp).contDiffAt.restrict_scalars ℝ
    have b : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ => localDeriv R ↑w) z :=
      (localDeriv_analytic r z hp).contDiffAt.restrict_scalars ℝ
    unfold beltramiPull
    simp only [div_eq_mul_inv]
    exact ((smooth.contDiffAt.comp z a).mul
      (Complex.conjCLE.contDiff.contDiffAt.comp z b)).mul (b.inv hd)
  · apply hasCompactSupport_iff_eventuallyEq.mpr
    filter_upwards [OnePoint.tendsto_coe_infty.eventually
      (vanish OnePoint.infty (by simp [E]))] with w hw
    change v (affine R w) = 0 at hw
    simp [beltramiPull, hw]
  · filter_upwards [pull_ae r fin μ, (nonsingular r fin).ae hv] with z h₁ h₂
    simp only [h₁, beltramiPull, h₂]

end Surface.Beltrami
