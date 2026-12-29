/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Realization
public import TeichmullerSpace.Rationality
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
/-! # The fixed point criterion and the exact role of uniformization -/
open Surface Topology Filter
open scoped Manifold OnePoint
namespace Thurston
open Sphere
open scoped Thurston.Sphere

/-- A holomorphic local coordinate with differentiable inverse preserves
the orientation defined via punctured neighborhoods. -/
theorem SameOrientation.of_inverse {u v : ℂ → ℂ} {p : ℂ}
    (hu : AnalyticAt ℂ u p) (hv : DifferentiableAt ℂ v (u p))
    (he : v ∘ u =ᶠ[𝓝 p] id) : SameOrientation p id u := by
  have hd := ((hv.hasDerivAt.comp p hu.differentiableAt.hasDerivAt).congr_of_eventuallyEq
    he.symm).unique (hasDerivAt_id p)
  apply SameOrientation.mul (d := dslope u p)
  · exact (hu.dslope p).eventually_analyticAt.mono fun _ h => h.continuousAt
  · rw [dslope_same]
    exact fun e => by simp [e] at hd
  · exact Eventually.of_forall fun y => (sub_smul_dslope u p y).symm

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- Postcomposing a marking with a biholomorphism to the standard sphere
gives a positive marking in the finite chart. -/
theorem positive_of_biholomorph (M : MarkedRiemannSurface S P) :
    letI := M.topology
    letI := M.charted
    ∀ e : M.X ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm → PositiveMarking (M.f.trans e) := by
  let := M.topology
  let := M.charted
  let := M.analytic
  intro e de di
  let b := (M.f.trans e).toOpenPartialHomeomorph.trans south
  change OrientedChart b
  apply (orientedChart_iff b).mpr
  intro k hk x hx bx
  let p := M.f x
  let a := chartAt ℂ p
  let c := M.f.toOpenPartialHomeomorph.trans a
  have ap : p ∈ a.source := mem_chart_source _ _
  have bp : e p ∈ south.source := bx.2
  have orient := (marking_iff M.f).mp M.orientation a (chart_mem_atlas _ _)
  apply ((orientedChart_iff c).mp orient k hk x hx ⟨trivial, ap⟩).trans
  let u := south ∘ e ∘ a.symm
  let v := a ∘ e.symm ∘ south.symm
  have hu : AnalyticAt ℂ u (a p) := by
    have t := analyticInCharts (p := p) (q := ((0 : ℂ) : Y)) de ap (by rw [chart_coe]; exact bp)
    rw [chart_coe] at t
    exact t
  have hv : DifferentiableAt ℂ v (u (a p)) := by
    have t := analyticInCharts (x := e p) (p := ((0 : ℂ) : Y)) (q := p) di
      (by rw [chart_coe]; exact bp) (by rw [e.symm_apply_apply]; exact ap)
    rw [chart_coe] at t
    rw [show u (a p) = south (e p) by simp only [u, Function.comp_apply, a.left_inv ap]]
    exact t.differentiableAt
  have he : v ∘ u =ᶠ[𝓝 (a p)] id := by
    have ht : Tendsto a.symm (𝓝 (a p)) (𝓝 p) :=
      by simpa only [a.left_inv ap] using (a.continuousAt_symm (a.map_source ap)).tendsto
    filter_upwards [a.open_target.mem_nhds (a.map_source ap),
      ((e.continuous.continuousAt.tendsto.comp ht).eventually
        (south.open_source.eventually_mem bp))] with z hz h
    change e (a.symm z) ∈ south.source at h
    simp only [u, v, Function.comp_apply, south.left_inv h, e.symm_apply_apply, a.right_inv hz, id]
  refine ((SameOrientation.of_inverse hu hv he).chart c (q := x) ⟨trivial, ap⟩ rfl).congr .rfl ?_
  filter_upwards [c.open_source.mem_nhds (show x ∈ c.source from ⟨trivial, ap⟩)] with y hy
  change south (e (a.symm (a (M.f y)))) = south (e (M.f y))
  rw [a.left_inv (show M.f y ∈ a.source from hy.2)]

/-- Genus zero uniformization for a given marked surface. -/
def Uniformizable (M : MarkedRiemannSurface S P) : Prop :=
  letI := M.topology
  letI := M.charted
  ∃ e : M.X ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm

theorem uniformizable_iff (M : MarkedRiemannSurface S P) :
    Uniformizable M ↔ ∃ (a : S ≃ₜ Y) (ha : PositiveMarking a),
      TeichmullerSpace.mk M = TeichmullerSpace.mk (ha.marked P) := by
  let := M.topology
  let := M.charted
  constructor
  · rintro ⟨e, de, di⟩
    have h := positive_of_biholomorph M e de di
    exact ⟨_, h, TeichmullerSpace.mk_eq_mk.mpr
      ⟨e, de, di, ContinuousMap.HomotopyRel.refl (M.f.trans e).toContinuousMap P,
        fun _ => (M.f.trans e).isHomeomorph⟩⟩
  · rintro ⟨a, ha, he⟩
    obtain ⟨e, de, di, _⟩ := TeichmullerSpace.mk_eq_mk.mp he
    exact ⟨e, de, di⟩

end Thurston
