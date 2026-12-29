/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Compact
public import TeichmullerSpace.Uniformization
public import Mathlib.Analysis.Complex.LocallyUniformLimit
@[expose] public section

open Topology TopologicalSpace Filter Set Metric Complex InnerProductSpace
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron
open scoped OnePoint Thurston.Sphere
open Thurston

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [SimplyConnectedSpace X] [SecondCountableTopology X]

theorem plane_of_divergence [NoncompactSpace X] {p : X} (a : DiskExhaustion X p)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X)
    (m : (0:ℂ) ∈ e.target) (z : e.symm 0 = p)
    (l : ∀ x, Tendsto (fun n => a.green e n x) atTop atTop) :
    ∃ f : X ≃ₜ ℂ, Hol f univ ∧ f p = 0 ∧
      ∀ j ∈ atlas ℂ X, ∀ w, f.symm w ∈ j.source → AnalyticAt ℂ (j ∘ f.symm) w := by
  apply parabolic_uniformization p
  intro h d b
  suffices ∀ x, h x = h p from fun x y => (this x).trans (this y).symm
  intro x
  by_cases q : x = p
  · rw [q]
  have u := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (l x))).congr'
    (a.magnitude_eventually he m z x)
  simp only [DiskExhaustion.magnitude,ite_eq_right q] at u
  have lim := u.const_mul (1+1)
  rw [mul_zero] at lim
  apply dist_le_zero.mp
  apply ge_of_tendsto lim
  obtain ⟨k,t⟩ := a.covers x
  filter_upwards [eventually_ge_atTop k] with n hn'
  have hn := a.mono hn' t
  have u : MapsTo (h ∘ (a.maps n).L) (ball 0 1)
      (closedBall ((h ∘ (a.maps n).L) 0) (1+1)) := by
    intro w _
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (b _) (b _))
  have q := Complex.dist_le_div_mul_dist_of_mapsTo_ball (a.reverse_diff d n) u ((a.maps n).maps hn)
  have v := (a.maps n).left (a.maps n).center
  rw [(a.maps n).zero] at v
  simpa only [Function.comp_apply,(a.maps n).left hn,v,div_one,dist_zero_right] using q

/-- Uniformization for simply connected Riemann surfaces. -/
theorem simply_connected_uniformization (p : X) :
    (∃ H : X ≃ₜ OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H.symm) ∨
    (∃ f : X ≃ₜ ℂ, Hol f univ ∧ f p = 0 ∧
      ∀ j ∈ atlas ℂ X, ∀ z, f.symm z ∈ j.source → AnalyticAt ℂ (j ∘ f.symm) z) ∨
    (∃ f : X ≃ₜ DiskSpace, Hol (fun x => (f x).val) univ ∧ (f p).val = 0 ∧
      ∀ j ∈ atlas ℂ X, ∀ w ∈ ball (0:ℂ) 1, back f w ∈ j.source →
        AnalyticAt ℂ (j ∘ back f) w) := by
  by_cases c : CompactSpace X
  · exact Or.inl compact_uniformization
  let : NoncompactSpace X := ⟨fun h => c ⟨h⟩⟩
  exact Or.inr (noncompact_uniformization p)

open Surface
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.hausdorff
  MarkedRiemannSurface.secondCountable MarkedRiemannSurface.charted MarkedRiemannSurface.analytic

theorem uniformizable_of_simply_connected {S : Type} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
    [CompactSpace S] [SimplyConnectedSpace S] {P : Set S}
    (M : MarkedRiemannSurface S P) : Uniformizable M := by
  let : CompactSpace M.X := M.f.symm.isClosedEmbedding.compactSpace
  let : SimplyConnectedSpace M.X := M.f.symm.toHomotopyEquiv.simplyConnectedSpace
  exact compact_uniformization (X := M.X)
end Uniformization.Perron
