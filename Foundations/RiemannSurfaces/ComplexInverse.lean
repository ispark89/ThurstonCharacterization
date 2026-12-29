/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import TeichmullerSpace
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section
/-! # The derivative of a locally injective holomorphic function -/
open Thurston Thurston.Sphere Set Filter Topology
namespace Surface
namespace SphereQuadratic
/-- A local inverse is continuous by open mapping, hence holomorphic
by the removable-singularity lift argument. -/
theorem derivative_of_injective {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    {V : Set ℂ} (hv : V ∈ 𝓝 z) (inj : InjOn f V) :
    deriv f z ≠ 0 := by
  let g := Function.invFunOn f V
  have left : ∀ᶠ t in 𝓝 z, g (f t) = t :=
    eventually_of_mem hv fun _ ht => inj.leftInvOn_invFunOn ht
  have opens (t) (atV : V ∈ 𝓝 t) (ht : AnalyticAt ℂ f t) :
      𝓝 (f t) ≤ Filter.map f (𝓝 t) := by
    apply ht.eventually_constant_or_nhds_le_map_nhds.resolve_left
    intro eq
    obtain ⟨u, ⟨he, hu⟩, hne⟩ := (((eq.and (eventually_mem_set.mpr atV)).filter_mono
      (nhdsWithin_le_nhds (s := {t}ᶜ))).and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    exact hne (inj hu (mem_of_mem_nhds atV) he)
  have open0 := opens z hv hf
  have gc : ∀ᶠ y in 𝓝 (f z), ContinuousAt g y := by
    apply Eventually.filter_mono open0
    rw [eventually_map]
    filter_upwards [hf.eventually_analyticAt, eventually_eventually_nhds.mpr
      (show ∀ᶠ y in 𝓝 z, y ∈ V from hv)] with y hy hv'
    rw [ContinuousAt, show g (f y) = y from inj.leftInvOn_invFunOn (mem_of_mem_nhds hv')]
    apply Tendsto.mono_left _ (opens y hv' hy)
    rw [tendsto_map'_iff]
    exact tendsto_id.congr' (eventually_of_mem hv' fun _ h => (inj.leftInvOn_invFunOn h).symm)
  have right : f ∘ g =ᶠ[𝓝 (f z)] id := by
    apply Eventually.filter_mono open0
    rw [eventually_map]
    exact left.mono fun _ h => congrArg f h
  have hg : AnalyticAt ℂ g (f z) := by
    apply analyticAt_lift gc (g := f) (by rwa [left.self_of_nhds]) (analyticAt_id.congr right.symm)
    filter_upwards [right.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hn
    exact fun e => hn (hw.symm.trans (e.trans right.self_of_nhds))
  have dg := hg.differentiableAt.hasDerivAt.comp z hf.differentiableAt.hasDerivAt
  have eq := dg.deriv
  rw [show deriv (g ∘ f) z = deriv id z from EventuallyEq.deriv_eq left, deriv_id] at eq
  intro he
  simp [he] at eq

end SphereQuadratic
end Surface
