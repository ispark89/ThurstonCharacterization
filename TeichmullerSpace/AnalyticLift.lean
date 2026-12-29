/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import TeichmullerSpace.MarkedRiemannSurface

@[expose] public section

/-! # A continuous local lift through a nonconstant holomorphic map is holomorphic. -/
open Topology Filter Set Metric
open scoped Manifold ContDiff
namespace Thurston

theorem analyticAt_of_eventually_diff {f : ℂ → ℂ} {x : ℂ}
    (h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) : AnalyticAt ℂ f x :=
  (show DifferentiableOn ℂ f {z | DifferentiableAt ℂ f z} from
    fun _ hz => DifferentiableAt.differentiableWithinAt hz).analyticAt h

/-- At a possible branch point we use the inverse function theorem on a punctured
neighborhood and then remove the singularity by continuity. -/
theorem analyticAt_lift {h g : ℂ → ℂ} {x : ℂ}
    (hc : ∀ᶠ z in 𝓝 x, ContinuousAt h z)
    (hg : AnalyticAt ℂ g (h x)) (hcomp : AnalyticAt ℂ (g ∘ h) x)
    (hne : ∀ᶠ z in 𝓝[≠] x, g (h z) ≠ g (h x)) :
    AnalyticAt ℂ h x := by
  have hd : ∀ᶠ w in 𝓝[≠] h x, deriv g w ≠ 0 := by
    rcases hg.deriv.eventually_eq_zero_or_eventually_ne_zero with hz | hz
    · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hz.and hg.eventually_analyticAt)
      have mem : ∀ᶠ z in 𝓝 x, h z ∈ ball (h x) r :=
        hc.self_of_nhds.eventually (ball_mem_nhds _ hr)
      obtain ⟨z, hne', hm⟩ := (hne.and (mem.filter_mono nhdsWithin_le_nhds)).exists
      apply False.elim
      apply hne'
      exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
        (fun _ hw => (hball hw).2.differentiableAt.differentiableWithinAt)
        (fun _ hw => (hball hw).1) hm (mem_ball_self hr)
    exact hz
  have ht : Tendsto h (𝓝[≠] x) (𝓝[≠] h x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.self_of_nhds.tendsto.mono_left nhdsWithin_le_nhds,
      hne.mono fun _ e eq => e (congrArg g eq)⟩
  have reg : ∀ᶠ z in 𝓝[≠] x, DifferentiableAt ℂ h z := by
    filter_upwards [ht.eventually hd, ht.mono_right nhdsWithin_le_nhds |>.eventually
      hg.eventually_analyticAt, hc.filter_mono nhdsWithin_le_nhds,
      hcomp.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z dn ga hz ha
    have inv := ga.hasStrictDerivAt.to_localInverse dn
    apply (inv.hasDerivAt.differentiableAt.comp z ha.differentiableAt).congr_of_eventuallyEq
    exact (hz.eventually (ga.hasStrictDerivAt.eventually_left_inverse dn)).mono fun _ e => e.symm
  obtain ⟨U, hU, hreg⟩ := eventually_nhdsWithin_iff.mp reg |>.exists_mem
  apply DifferentiableOn.analyticAt _ hU
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU).mp
    ⟨?_, hc.self_of_nhds⟩
  exact fun z hz => (hreg z hz.1 hz.2).differentiableWithinAt

end Thurston
