/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.Frames

@[expose] public section
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Complex
open Surface.Weyl Surface.Beltrami Quasiconformal.Tensor
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Hubbard

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  {P : Set X} {q : QuadraticDifferential P} {K L : ℝ} {g : X ≃ₜ Z}
abbrev transitionD (x x' t : X) : ℂ :=
  deriv (chartAt ℂ x' ∘ (chartAt ℂ x).symm) (chartAt ℂ x t)

omit [T2Space X] in
theorem changeD {x x' t : X} (hx : t ∈ (chartAt ℂ x).source)
    (hx' : t ∈ (chartAt ℂ x').source) :
    HasFDerivAt (chartAt ℂ x' ∘ (chartAt ℂ x).symm) (scale (transitionD x x' t))
      (chartAt ℂ x t) := by
  let : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) le_top
  let a := chartAt ℂ x
  let b := chartAt ℂ x'
  have dr : DifferentiableAt ℂ (b ∘ a.symm) (a t) := mdifferentiableAt_iff_differentiableAt.mp
    (((mdifferentiable_chart (I := 𝓘(ℂ)) x').1.mdifferentiableAt
      (b.open_source.mem_nhds (by rwa [a.left_inv hx]))).comp _
      ((mdifferentiable_chart (I := 𝓘(ℂ)) x).2.mdifferentiableAt
        (a.open_target.mem_nhds (a.map_source hx))))
  exact dr.hasDerivAt.hasFDerivAt.restrictScalars ℝ

omit [T2Space X] [T2Space Z] in
theorem rep_change {x x' t : X} {y y' : Z} (hx : t ∈ (chartAt ℂ x).source)
    (hx' : t ∈ (chartAt ℂ x').source) (hy : g t ∈ (chartAt ℂ y).source)
    (hy' : g t ∈ (chartAt ℂ y').source)
    (df : DifferentiableAt ℝ (rep g x' y') (chartAt ℂ x' t)) :
    HasFDerivAt (rep g x y) ((scale (transitionD y' y (g t))).comp
      ((fderiv ℝ (rep g x' y') (chartAt ℂ x' t)).comp (scale (transitionD x x' t))))
      (chartAt ℂ x t) := by
  let a := chartAt ℂ x
  let b := chartAt ℂ y
  let c := chartAt ℂ x'
  let d := chartAt ℂ y'
  have e1 : (c ∘ a.symm) (a t) = c t := by simp [a.left_inv hx]
  have e2 : (rep g x' y' ∘ (c ∘ a.symm)) (a t) = d (g t) := by
    rw [Function.comp_apply,e1]
    exact congrArg (d ∘ g) (c.left_inv hx')
  have dt : HasFDerivAt (rep g x' y') (fderiv ℝ (rep g x' y') (c t)) ((c ∘ a.symm) (a t)) := by
    rw [e1]; exact df.hasFDerivAt
  have du : HasFDerivAt (b ∘ d.symm) (scale (transitionD y' y (g t)))
      ((rep g x' y' ∘ (c ∘ a.symm)) (a t)) := by rw [e2]; exact changeD hy' hy
  have d1 := dt.comp (a t) (changeD hx hx')
  have d2 := du.comp (a t) d1
  apply d2.congr_of_eventuallyEq
  have ca := a.continuousAt_symm (a.map_source hx)
  have to_t : Tendsto a.symm (𝓝 (a t)) (𝓝 t) := by
    simpa only [a.left_inv hx] using ca.tendsto
  filter_upwards [to_t (c.open_source.mem_nhds hx'),
    (g.continuous.continuousAt.tendsto.comp to_t) (d.open_source.mem_nhds hy')] with z hz h
  change b (g (a.symm z)) = b (d.symm (d (g (c.symm (c (a.symm z))))))
  change g (a.symm z) ∈ d.source at h
  rw [c.left_inv hz,d.left_inv h]

def Covariant (r : Z → ℂ → ℝ) : Prop :=
  ∀ (y y' t : Z), t ∈ (chartAt ℂ y).source → t ∈ (chartAt ℂ y').source →
    r y (chartAt ℂ y t) = r y' (chartAt ℂ y' t) * ‖transitionD y y' t‖

/- Transport a frame to the requested preferred coordinates.
Only the square of the root is constrained. -/
omit [T2Space X] [T2Space Z] in
theorem transport_frame {r : Z → ℂ → ℝ} (cov : Covariant r)
    {x x' t : X} {y y' : Z} (hx : t ∈ (chartAt ℂ x).source)
    (hx' : t ∈ (chartAt ℂ x').source) (hy : g t ∈ (chartAt ℂ y).source)
    (hy' : g t ∈ (chartAt ℂ y').source)
    (df : DifferentiableAt ℝ (rep g x y) (chartAt ℂ x t))
    (nz : coeff q x (chartAt ℂ x t) ≠ 0) :
    let W := quantities q g r x' y' t
    let b := r y (chartAt ℂ y (g t))
    ∃ (d : ℂ) (T : ℂ →L[ℝ] ℂ), d ≠ 0 ∧ d^2 = -coeff q x (chartAt ℂ x t) ∧
      fderiv ℝ (rep g x y) (chartAt ℂ x t) = T.comp (scale d) ∧
      b * ‖T 1‖ = W.1 ∧ b ^ 2 * jac T = W.2 := by
  let a := chartAt ℂ x
  let c := chartAt ℂ x'
  let u := transitionD x x' t
  let v := transitionD y' y (g t)
  let w := root (coeff q x' (c t))
  let T := frame q g x' y' (c t)
  have np : t ∉ P := fun h =>
    nz (q.zero_off ⟨a,chart_mem_atlas _ _⟩ _ (.inr (by change a.symm (a t) ∈ P; rwa [a.left_inv hx])))
  have ds : (w*u)^2 = -coeff q x (a t) := by
    have ch : coeff q x (a t) = coeff q x' (c t) * u^2 :=
      q.overlap ⟨a,chart_mem_atlas _ _⟩ ⟨c,chart_mem_atlas _ _⟩ t hx hx' np
    rw [mul_pow,show w^2 = -coeff q x' (c t) from sq_root _,ch,neg_mul]
  have nd : w*u ≠ 0 := fun h => neg_ne_zero.mpr nz (ds.symm.trans (by rw [h]; norm_num))
  have nw := left_ne_zero_of_mul nd
  have de := (rep_change hx hx' hy hy' (rep_change hx' hx hy' hy df).differentiableAt).fderiv
  refine ⟨w*u,(scale v).comp T,nd,ds,?_,?_,?_⟩
  · rw [de]
    ext1 z
    change (fderiv ℝ (rep g x' y') (c t) (z*u)) * v =
      (fderiv ℝ (rep g x' y') (c t) ((z*(w*u))*w⁻¹)) * v
    rw [show z * (w*u) * w⁻¹ = z*u by field_simp]
  · change r y _ * ‖T 1 * v‖ = r y' _ * ‖T 1‖
    rw [norm_mul,cov y' y _ hy' hy]
    dsimp only [v]
    ring
  · change r y _ ^ 2 * jac ((scale v).comp T) = r y' _ ^ 2 * jac T
    rw [jac_scale_comp,cov y' y _ hy' hy]
    dsimp only [v]
    ring

end Teichmuller.Hubbard
