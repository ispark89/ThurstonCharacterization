/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.FiniteAtlas
public import Foundations.Quasiconformal.Tensor.SurfaceProjection
public import Foundations.Quasiconformal.Tensor.SurfaceTensors
public import Mathlib.Analysis.Complex.Schwarz
public import Foundations.Quasiconformal.Beltrami.BeltramiQuotHomeo
public import Foundations.Quasiconformal.Beltrami.BeltramiTransfer
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section
open Surface Surface.FiniteType
/-! # Comparison with the finite-type Teichmüller atlas

The additional analytic hypotheses concern the projection for one surface
at a time. They consist of holomorphy on the compatible tensor ball
and a surjective differential at one representative per fibre. The
finite-dimensional transverse slices, their C¹ regularity, and the
needed holomorphic local sections follow from these inputs. No hypothesis concerns a map of Teichmüller spaces.
-/

open Surface Thurston Set Filter Topology
open scoped Manifold ContDiff
noncomputable section

namespace Quasiconformal.Tensor

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Cauchy estimate applied to the translated difference of two germs
shows continuity of the first derivative. Only the slice is finite dimensional. -/
private theorem holomorphic_C1 [FiniteDimensional ℂ E] {f : E → E} {z : E}
    (hf : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ f x) : ContDiffAt ℂ 1 f z := by
  let := FiniteDimensional.proper ℂ E
  obtain ⟨U,hU,op,zu⟩ := mem_nhds_iff.mp hf
  have df : ∀ x ∈ U, DifferentiableAt ℂ f x := fun x hx => hU hx
  refine contDiffAt_one_iff.mpr ⟨fderiv ℂ f,U,op.mem_nhds zu,?_,fun x hx => (df x hx).hasFDerivAt⟩
  intro x hx
  apply ContinuousAt.continuousWithinAt
  obtain ⟨r,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  have unif := (isCompact_closedBall x r).uniformContinuousOn_of_continuous
    (show ContinuousOn f (Metric.closedBall x r) from fun y hy =>
      (df y (sub hy)).continuousAt.continuousWithinAt)
  apply Metric.continuousAt_iff.mpr
  intro ε e
  obtain ⟨δ,dp,d⟩ := Metric.uniformContinuousOn_iff.mp unif (ε * r / 8) (by positivity)
  refine ⟨min δ (r/2),by positivity,?_⟩
  intro y hy
  obtain ⟨small,close⟩ := lt_min_iff.mp hy
  let a (u : E) := y + u
  let b (u : E) := x + u
  let g : E → E := (f ∘ a) - (f ∘ b)
  have near (u : E) (hu : u ∈ Metric.ball (0 : E) (r/2)) :
      a u ∈ Metric.closedBall x r ∧ b u ∈ Metric.closedBall x r := by
    rw [Metric.mem_ball,dist_zero_right] at hu
    simp only [Metric.mem_closedBall,a,b,dist_self_add_left]
    have := dist_triangle (y + u) y x
    rw [dist_self_add_left] at this
    constructor <;> linarith
  have bound (u : E) (hu : u ∈ Metric.ball (0 : E) (r/2)) : ‖g u‖ < ε * r / 8 := by
    obtain ⟨ha,hb⟩ := near u hu
    change ‖f (a u) - f (b u)‖ < ε * r / 8
    rw [← dist_eq_norm]
    exact d _ ha _ hb (by simpa only [a,b,dist_add_right] using small)
  have D (u : E) (hu : u ∈ Metric.ball (0 : E) (r/2)) :
      HasFDerivAt g (fderiv ℂ f (a u) - fderiv ℂ f (b u)) u := by
    obtain ⟨ha,hb⟩ := near u hu
    exact ((df _ (sub ha)).hasFDerivAt.comp (f := a) u
        ((hasFDerivAt_id (𝕜 := ℂ) u).const_add y)).sub
      ((df _ (sub hb)).hasFDerivAt.comp (f := b) u
        ((hasFDerivAt_id (𝕜 := ℂ) u).const_add x))
  have h0 : (0 : E) ∈ Metric.ball (0 : E) (r/2) := Metric.mem_ball_self (by positivity)
  have cg : MapsTo g (Metric.ball (0 : E) (r/2)) (Metric.closedBall (g 0) (ε*r/4)) := by
    intro u hu
    rw [Metric.mem_closedBall,dist_eq_norm]
    linarith [bound u hu,bound 0 h0,norm_sub_le (g u) (g 0)]
  have dg : DifferentiableOn ℂ g (Metric.ball (0 : E) (r/2)) :=
    fun u hu => (D u hu).differentiableAt.differentiableWithinAt
  have estimate := Complex.norm_fderiv_le_div_of_mapsTo_ball dg cg (by positivity)
  rw [(D _ h0).fderiv] at estimate
  simp only [a,b,add_zero] at estimate
  rw [dist_eq_norm]
  exact estimate.trans_lt ((div_lt_iff₀ (by positivity : 0 < r/2)).mpr (by nlinarith))

private theorem inverse_germ [CompleteSpace E] {f : E → E} {L : E ≃L[ℂ] E}
    (hf : ContDiffAt ℂ 1 f 0) (hd : HasFDerivAt f (L : E →L[ℂ] E) 0) :
    ∃ g : E → E, Tendsto g (𝓝 (f 0)) (𝓝 0) ∧ (∀ᶠ z in 𝓝 (f 0), f (g z) = z) ∧
      ∀ᶠ z in 𝓝 (f 0), DifferentiableAt ℂ g z := by
  have h := hf.hasStrictFDerivAt hd one_ne_zero
  refine ⟨hf.localInverse hd one_ne_zero, h.localInverse_tendsto, h.eventually_right_inverse, ?_⟩
  exact ((hf.to_localInverse hd one_ne_zero).eventually (by simp)).mono
    fun _ k => k.differentiableAt one_ne_zero

/-- Derivative of the pullback on tensor-valued discs. -/
theorem pull_deriv {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {R : X → Y}
    (a : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R) (f : ∀ y, (R ⁻¹' {y}).Finite)
    {m : ℂ → Ball Y} {t : ℂ} (hm : Family t m) :
    deriv (fun z => (pullBall a f (m z)).val) t =
      pull a f (deriv (fun z => (m z).val) t) :=
  ((pull a f).hasFDerivAt.comp_hasDerivAt t hm.self_of_nhds.hasDerivAt).deriv

end Quasiconformal.Tensor
end

