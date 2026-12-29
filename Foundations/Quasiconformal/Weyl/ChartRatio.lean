/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.WeylJacobian
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import TeichmullerSpace.Uniqueness

@[expose] public section
/-! # The Beltrami ratio is independent of the target chart -/
open Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace Surface.Weyl
open Beltrami

/-- Read the target in a chart, optionally reflecting all target coordinates. -/
def chartValue {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    (p : ℂ → Z) (b : Bool) (y : Z) : ℂ → ℂ :=
  if b then (fun z => star ((chartAt ℂ y) (p z))) else (chartAt ℂ y ∘ p)

private theorem change_coefficients {f g w : ℂ → ℂ} {z : ℂ}
    (df : DifferentiableAt ℝ f z) (dw : DifferentiableAt ℂ w (f z))
    (eq : g =ᶠ[𝓝 z] w ∘ f) :
    ∃ a : ℂ, dz (fderiv ℝ g z) = dz (fderiv ℝ f z) * a ∧
      dbar (fderiv ℝ g z) = dbar (fderiv ℝ f z) * a := by
  let a := deriv w (f z)
  let L := (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ
  have d : HasFDerivAt w L (f z) := dw.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have app (x : ℂ) : (L.comp (fderiv ℝ f z)) x = fderiv ℝ f z x * a := rfl
  refine ⟨a, ?_⟩
  rw [((d.comp z df.hasFDerivAt).congr_of_eventuallyEq eq).fderiv]
  simp only [dz, dbar, app]
  constructor <;> ring

private theorem chart_coefficients {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) ω Z] {p : ℂ → Z} {z : ℂ} (cp : ContinuousAt p z) (b : Bool)
    (i j : Z) (hi : p z ∈ (chartAt ℂ i).source) (hj : p z ∈ (chartAt ℂ j).source)
    (di : DifferentiableAt ℝ (chartValue p b i) z) :
    ∃ a : ℂ, dz (fderiv ℝ (chartValue p b j) z) = dz (fderiv ℝ (chartValue p b i) z) * a ∧
      dbar (fderiv ℝ (chartValue p b j) z) = dbar (fderiv ℝ (chartValue p b i) z) * a := by
  let c := chartAt ℂ i
  let e := chartAt ℂ j
  have d : DifferentiableAt ℂ (e ∘ c.symm) (c (p z)) :=
    (Thurston.analyticInCharts (f := id) (p := i) (q := j) (x := p z)
      mdifferentiable_id hi hj).differentiableAt
  have near : ∀ᶠ u in 𝓝 z, p u ∈ c.source := cp.eventually (c.open_source.mem_nhds hi)
  cases b
  · refine change_coefficients di d ?_
    filter_upwards [near] with u hu
    exact congrArg e (c.left_inv hu).symm
  · refine change_coefficients di d.star_star ?_
    filter_upwards [near] with u hu
    change star (e (p u)) = star (e (c.symm (star (star (c (p u))))))
    rw [star_star, c.left_inv hu]

/-- Both Wirtinger coefficients are multiplied by the same scalar under
a holomorphic change of target coordinates. The reverse transition also
handles points where the denominator vanishes. -/
theorem chart_ratio {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) ω Z] {p : ℂ → Z} {z : ℂ} (cp : ContinuousAt p z)
    (b : Bool) (i j : Z) (hi : p z ∈ (chartAt ℂ i).source) (hj : p z ∈ (chartAt ℂ j).source)
    (di : DifferentiableAt ℝ (chartValue p b i) z) (dj : DifferentiableAt ℝ (chartValue p b j) z) :
    dbar (fderiv ℝ (chartValue p b i) z) / dz (fderiv ℝ (chartValue p b i) z) =
    dbar (fderiv ℝ (chartValue p b j) z) / dz (fderiv ℝ (chartValue p b j) z) := by
  obtain ⟨a, x, y⟩ := chart_coefficients cp b i j hi hj di
  by_cases ha : a = 0
  · obtain ⟨c, u, _⟩ := chart_coefficients cp b j i hj hi dj
    rw [u, x, ha, mul_zero, zero_mul, div_zero, div_zero]
  rw [x, y, mul_div_mul_right _ _ ha]

end Surface.Weyl
end
