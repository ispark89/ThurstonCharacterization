/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.QuasiconformalLift
public import Foundations.RiemannSurfaces.ComplexInverse

@[expose] public section
open Surface Surface.FiniteType
/-! # Local inverse in the target chart of an embedded holomorphic strip -/
open Thurston Set Filter Topology
open scoped Manifold ContDiff
namespace RiemannSurface.Cylinders

/-- On the overlap with the target chart the derivative is nonzero.
The inverse germ at the center agrees with the holomorphic inverse germ
at each nearby point. -/
theorem local_strip_inverse {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {D : Set ℂ} {v : ℂ → Z} {y : ℂ} (op : IsOpen D) (hy : y ∈ D)
    (dv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) v D) (inj : Set.InjOn v D) :
    ∃ w : ℂ → ℂ, w (chartAt ℂ (v y) (v y)) = y ∧ ContinuousAt w (chartAt ℂ (v y) (v y)) ∧
      ∀ᶠ t in 𝓝 (chartAt ℂ (v y) (v y)), DifferentiableAt ℂ w t ∧
        chartAt ℂ (v y) (v (w t)) = t := by
  let : IsManifold 𝓘(ℂ) 1 Z := IsManifold.of_le (n := ω) le_top
  let a := chartAt ℂ (v y)
  let f := a ∘ v
  let U := D ∩ v ⁻¹' a.source
  have ou : IsOpen U := dv.continuousOn.isOpen_inter_preimage op a.open_source
  have yu : y ∈ U := ⟨hy,mem_chart_source _ _⟩
  have j : InjOn f U := a.injOn.comp (inj.mono inter_subset_left) (fun _ h => h.2)
  have analytic (x : ℂ) (hx : x ∈ U) : AnalyticAt ℂ f x := by
    apply analyticAt_of_eventually_diff
    filter_upwards [ou.eventually_mem hx] with z hz
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ)) (v y)).mdifferentiableAt hz.2).comp z
        (dv.mdifferentiableAt (op.mem_nhds hz.1)))
  have nz (x : ℂ) (hx : x ∈ U) : deriv f x ≠ 0 :=
    SphereQuadratic.derivative_of_injective (analytic x hx) (ou.mem_nhds hx) j
  let d := (analytic y yu).hasStrictDerivAt
  let w := d.localInverse f (deriv f y) y (nz y yu)
  have left : ∀ᶠ x in 𝓝 y, w (f x) = x := d.eventually_left_inverse (nz y yu)
  refine ⟨w,left.self_of_nhds,(d.to_localInverse (nz y yu)).hasDerivAt.continuousAt,?_⟩
  change ∀ᶠ t in 𝓝 (f y), DifferentiableAt ℂ w t ∧ f (w t) = t
  rw [← d.map_nhds_eq (nz y yu),eventually_map]
  filter_upwards [ou.eventually_mem yu,left.eventually_nhds] with x hx lx
  refine ⟨?_,congrArg f lx.self_of_nhds⟩
  let dx := (analytic x hx).hasStrictDerivAt
  apply (dx.to_localInverse (nz x hx)).hasDerivAt.differentiableAt.congr_of_eventuallyEq
  rw [Filter.EventuallyEq,← dx.map_nhds_eq (nz x hx),eventually_map]
  filter_upwards [lx,dx.eventually_left_inverse (nz x hx)] with z a b
  exact a.trans b.symm

end RiemannSurface.Cylinders
