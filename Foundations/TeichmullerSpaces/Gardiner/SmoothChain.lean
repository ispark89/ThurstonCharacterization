/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothRepresentative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-! # Positive C¹ maps in complex charts

The Wirtinger inequality is a positive real determinant condition. This makes
it independent of the chosen source and target charts and stable under
composition and local inversion.
-/

open Set Filter Topology Complex Surface Surface.Beltrami Surface.Weyl
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner

/-- The local condition in the definition of `PositiveC1`. -/
def ChartPositive (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ContDiffAt ℝ 1 f z ∧ ‖dbar (fderiv ℝ f z)‖ < ‖dz (fderiv ℝ f z)‖

private theorem det_jac (L : ℂ →L[ℝ] ℂ) : L.det = jac L := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, jac]
  ring

variable {f g : ℂ → ℂ} {z : ℂ}

theorem chartPositive_iff :
    ChartPositive f z ↔ ContDiffAt ℝ 1 f z ∧ 0 < (fderiv ℝ f z).det := by
  rw [det_jac, jac_eq, sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rfl

theorem ChartPositive.congr (h : ChartPositive f z) (e : g =ᶠ[𝓝 z] f) :
    ChartPositive g z := by
  refine ⟨h.1.congr_of_eventuallyEq e, ?_⟩
  rw [e.fderiv_eq]
  exact h.2

theorem chartPositive_id (z : ℂ) : ChartPositive id z := by
  refine chartPositive_iff.mpr ⟨contDiffAt_id, ?_⟩
  rw [fderiv_id]
  change 0 < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
  simp

theorem ChartPositive.comp (hg : ChartPositive g (f z)) (hf : ChartPositive f z) :
    ChartPositive (g ∘ f) z := by
  refine chartPositive_iff.mpr ⟨hg.1.comp z hf.1, ?_⟩
  rw [fderiv_comp z (hg.1.differentiableAt one_ne_zero) (hf.1.differentiableAt one_ne_zero)]
  change 0 < LinearMap.det ((fderiv ℝ g (f z)).toLinearMap.comp (fderiv ℝ f z).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (chartPositive_iff.mp hg).2 (chartPositive_iff.mp hf).2

/-- An orientation-preserving C¹ germ has an orientation-preserving C¹ inverse.
Only the left inverse identity on a neighborhood is needed. -/
theorem ChartPositive.localInverse (hf : ChartPositive f z)
    (hgf : ∀ᶠ w in 𝓝 z, g (f w) = w) : ChartPositive g (f z) := by
  have hd := (chartPositive_iff.mp hf).2
  let e := ((fderiv ℝ f z).toLinearMap.equivOfDetNeZero hd.ne').toContinuousLinearEquiv
  have he : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ f z := rfl
  have df : HasFDerivAt f (e : ℂ →L[ℝ] ℂ) z := by
    rw [he]
    exact (hf.1.differentiableAt one_ne_zero).hasFDerivAt
  have d := hf.1.hasStrictFDerivAt df one_ne_zero
  refine chartPositive_iff.mpr ⟨(hf.1.to_localInverse df one_ne_zero).congr_of_eventuallyEq
    (d.localInverse_unique hgf), ?_⟩
  rw [(d.to_local_left_inverse hgf).hasFDerivAt.fderiv, ContinuousLinearEquiv.det_coe_symm, he]
  exact inv_pos.mpr hd

theorem ChartPositive.of_analytic (h : AnalyticAt ℂ f z) {V : Set ℂ} (hv : V ∈ 𝓝 z)
    (inj : InjOn f V) : ChartPositive f z := by
  have ne := Surface.SphereQuadratic.derivative_of_injective h hv inj
  have d : HasFDerivAt f (Quasiconformal.Tensor.scale (deriv f z)) z :=
    h.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  refine ⟨(h.contDiffAt (n := 1)).restrict_scalars ℝ, ?_⟩
  rw [d.fderiv]
  have hb : dbar (Quasiconformal.Tensor.scale (deriv f z)) = 0 := by
    change (1 * deriv f z + I * (I * deriv f z)) / 2 = 0
    rw [← mul_assoc, I_mul_I]
    ring
  have hz : dz (Quasiconformal.Tensor.scale (deriv f z)) = deriv f z := by
    change (1 * deriv f z - I * (I * deriv f z)) / 2 = deriv f z
    rw [← mul_assoc, I_mul_I]
    ring
  rw [hb, hz, norm_zero]
  exact norm_pos_iff.mpr ne

variable {X Z W : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [TopologicalSpace W] [ChartedSpace ℂ W]

private theorem eventually_in_chart (u : X ≃ₜ Z) {x i : X} {j : Z}
    (hx : x ∈ (chartAt ℂ i).source) (hy : u x ∈ (chartAt ℂ j).source) :
    ∀ᶠ w in 𝓝 (chartAt ℂ i x), u ((chartAt ℂ i).symm w) ∈ (chartAt ℂ j).source := by
  let a := chartAt ℂ i
  have hs : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
    simpa only [a.left_inv hx] using (a.continuousAt_symm (a.map_source hx)).tendsto
  exact (u.continuous.continuousAt.tendsto.comp hs).eventually
    ((chartAt ℂ j).open_source.mem_nhds hy)

theorem chartPositive_trans {u : X ≃ₜ Z} {v : Z ≃ₜ W} {x i : X} {j : Z} {k : W}
    (hx : x ∈ (chartAt ℂ i).source) (hy : u x ∈ (chartAt ℂ j).source)
    (hu : ChartPositive (chartAt ℂ j ∘ u ∘ (chartAt ℂ i).symm) (chartAt ℂ i x))
    (hv : ChartPositive (chartAt ℂ k ∘ v ∘ (chartAt ℂ j).symm) (chartAt ℂ j (u x))) :
    ChartPositive (chartAt ℂ k ∘ (u.trans v) ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) := by
  let F := chartAt ℂ j ∘ u ∘ (chartAt ℂ i).symm
  let G := chartAt ℂ k ∘ v ∘ (chartAt ℂ j).symm
  have e : F (chartAt ℂ i x) = chartAt ℂ j (u x) := by
    simp only [F, Function.comp_apply, (chartAt ℂ i).left_inv hx]
  apply (ChartPositive.comp (f := F) (g := G) (by rwa [e]) hu).congr
  filter_upwards [eventually_in_chart u hx hy] with w hw
  exact congrArg (fun y => chartAt ℂ k (v y)) ((chartAt ℂ j).left_inv hw).symm

theorem PositiveC1.refl (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] :
    PositiveC1 (Homeomorph.refl X) := by
  intro x
  apply (chartPositive_id (chartAt ℂ x x)).congr
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds
    ((chartAt ℂ x).map_source (mem_chart_source _ _))] with w hw
  exact (chartAt ℂ x).right_inv hw

theorem PositiveC1.trans {u : X ≃ₜ Z} {v : Z ≃ₜ W} (hu : PositiveC1 u)
    (hv : PositiveC1 v) : PositiveC1 (u.trans v) := by
  intro x
  exact chartPositive_trans (u := u) (v := v) (i := x) (j := u x) (k := v (u x))
    (mem_chart_source _ _) (mem_chart_source _ _) (hu x) (hv (u x))

theorem PositiveC1.symm {u : X ≃ₜ Z} (hu : PositiveC1 u) : PositiveC1 u.symm := by
  intro y
  obtain ⟨x, rfl⟩ := u.surjective y
  change ChartPositive (chartAt ℂ (u.symm (u x)) ∘ u.symm ∘ (chartAt ℂ (u x)).symm)
    (chartAt ℂ (u x) (u x))
  rw [u.symm_apply_apply]
  let a := chartAt ℂ x
  let b := chartAt ℂ (u x)
  let F := b ∘ u ∘ a.symm
  let G := a ∘ u.symm ∘ b.symm
  have hx : x ∈ a.source := mem_chart_source _ _
  have hy : u x ∈ b.source := mem_chart_source _ _
  have e : F (a x) = b (u x) := by simp only [F, Function.comp_apply, a.left_inv hx]
  have left : ∀ᶠ w in 𝓝 (a x), G (F w) = w := by
    filter_upwards [a.open_target.mem_nhds (a.map_source hx), eventually_in_chart u hx hy]
      with w hw hw'
    change u (a.symm w) ∈ b.source at hw'
    simp only [G, F, Function.comp_apply, b.left_inv hw', u.symm_apply_apply, a.right_inv hw]
  have inv := ChartPositive.localInverse (f := F) (g := G) (z := a x) (hu x) left
  rw [e] at inv
  exact inv

variable [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Z]

theorem chartPositive_of_holomorphic {u : X ≃ₜ Z}
    (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) {x i : X} {j : Z}
    (hx : x ∈ (chartAt ℂ i).source) (hy : u x ∈ (chartAt ℂ j).source) :
    ChartPositive (chartAt ℂ j ∘ u ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) := by
  let a := chartAt ℂ i
  let b := chartAt ℂ j
  let V := a.target ∩ (u ∘ a.symm) ⁻¹' b.source
  have hv : V ∈ 𝓝 (a x) :=
    inter_mem (a.open_target.mem_nhds (a.map_source hx)) (eventually_in_chart u hx hy)
  apply ChartPositive.of_analytic (Thurston.analyticInCharts h hx hy) hv
  intro w hw z hz e
  exact a.symm.injOn hw.1 hz.1 (u.injective (b.injOn hw.2 hz.2 e))

theorem PositiveC1.of_holomorphic {u : X ≃ₜ Z} (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) :
    PositiveC1 u := by
  intro x
  exact chartPositive_of_holomorphic (u := u) h (mem_chart_source _ _) (mem_chart_source _ _)

/-- The real Jacobian sign and C¹ regularity survive any change between
preferred charts on the source and target. -/
theorem ChartPositive.rechart {u : X ≃ₜ Z} {x i i' : X} {j j' : Z}
    (h : ChartPositive (chartAt ℂ j ∘ u ∘ (chartAt ℂ i).symm) (chartAt ℂ i x))
    (hx : x ∈ (chartAt ℂ i).source) (hy : u x ∈ (chartAt ℂ j).source)
    (hx' : x ∈ (chartAt ℂ i').source) (hy' : u x ∈ (chartAt ℂ j').source) :
    ChartPositive (chartAt ℂ j' ∘ u ∘ (chartAt ℂ i').symm) (chartAt ℂ i' x) := by
  have pre := chartPositive_of_holomorphic (u := Homeomorph.refl X)
    (x := x) (i := i') (j := i) mdifferentiable_id hx' hx
  have post := chartPositive_of_holomorphic (u := Homeomorph.refl Z)
    (x := u x) (i := j) (j := j') mdifferentiable_id hy hy'
  have mid := chartPositive_trans (u := Homeomorph.refl X) (v := u)
    (x := x) (i := i') (j := i) (k := j) hx' hx pre h
  exact chartPositive_trans (u := u) (v := Homeomorph.refl Z)
    (x := x) (i := i') (j := j) (k := j') hx' hy mid post

theorem PositiveC1.in_charts {u : X ≃ₜ Z} (h : PositiveC1 u) {x i : X} {j : Z}
    (hx : x ∈ (chartAt ℂ i).source) (hy : u x ∈ (chartAt ℂ j).source) :
    ChartPositive (chartAt ℂ j ∘ u ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) :=
  ChartPositive.rechart (u := u) (i := x) (j := u x)
    (h x) (mem_chart_source _ _) (mem_chart_source _ _) hx hy

/-- A single suitable chart pair around each point suffices. -/
theorem PositiveC1.of_charts {u : X ≃ₜ Z} (h : ∀ x : X, ∃ i : X, ∃ j : Z,
    x ∈ (chartAt ℂ i).source ∧ u x ∈ (chartAt ℂ j).source ∧
    ChartPositive (chartAt ℂ j ∘ u ∘ (chartAt ℂ i).symm) (chartAt ℂ i x)) :
    PositiveC1 u := by
  intro x
  obtain ⟨i, j, hx, hy, hc⟩ := h x
  exact ChartPositive.rechart (u := u) (i' := x) (j' := u x)
    hc hx hy (mem_chart_source _ _) (mem_chart_source _ _)

end Teichmuller.Gardiner
end
