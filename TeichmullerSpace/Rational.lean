/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Sphere
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! # Continuous rational sphere maps are holomorphic, including at poles and infinity. -/
open Topology Filter Set
open scoped Manifold
section
open scoped ContDiff
namespace Thurston

/-- Removability across finitely many points for maps of Riemann surfaces. -/
theorem mdiff_off_finite {X Y : Type} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y] {s : Set X} (hs : s.Finite)
    {f : X → Y} (hf : Continuous f) (reg : ∀ x ∉ s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  intro x
  let a := chartAt ℂ x
  let b := chartAt ℂ (f x)
  let g := b ∘ f ∘ a.symm
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : f x ∈ b.source := mem_chart_source _ _
  have ht : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
    simpa only [a.left_inv ax] using (a.continuousAt_symm (a.map_source ax)).tendsto
  have hc : ContinuousAt g (a x) := by
    exact (b.continuousAt (show f (a.symm (a x)) ∈ b.source by rwa [a.left_inv ax])).comp
      (f := f ∘ a.symm) (hf.continuousAt.comp (f := a.symm) (a.continuousAt_symm (a.map_source ax)))
  have hw : (s \ {x})ᶜ ∈ 𝓝 x := hs.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  have hreg : ∀ᶠ z in 𝓝[≠] a x, DifferentiableAt ℂ g z := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ht hw),
      nhdsWithin_le_nhds (a.open_target.mem_nhds (a.map_source ax)),
      nhdsWithin_le_nhds ((hf.continuousAt.tendsto.comp ht) (b.open_source.mem_nhds bx))]
      with z hn hz ha hb
    have out : a.symm z ∉ s := fun h => hz ⟨h, fun e => hn
      ((a.right_inv ha).symm.trans (congrArg a e))⟩
    have d := ((inCharts (p := x) (q := f x) (f := f) (a.map_target ha) hb).mp (reg _ out)).2
    rw [show chartAt ℂ x (a.symm z) = z from a.right_inv ha] at d
    exact d
  obtain ⟨U, hU, h⟩ := (eventually_nhdsWithin_iff.mp hreg).exists_mem
  have diff : DifferentiableOn ℂ g U :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU).mp
      ⟨fun z hz => (h z hz.1 hz.2).differentiableWithinAt, hc⟩
  exact (inCharts (p := x) (q := f x) (f := f) ax bx).mpr
    ⟨hf.continuousAt, diff.differentiableAt hU⟩

end Thurston
end

open scoped OnePoint
namespace Thurston
open Sphere
open scoped Thurston.Sphere

theorem RationalOnSphere.mdifferentiable {R : Y → Y} (hR : RationalOnSphere R) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R := by
  classical
  obtain ⟨hc, p, q, hq, _, eq⟩ := hR
  let E : Set Y := insert (∞ : Y) (OnePoint.some '' (q.roots.toFinset : Set ℂ))
  have ef : E.Finite := (q.roots.toFinset.finite_toSet.image _).insert _
  apply mdiff_off_finite ef hc
  intro y hy
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun h => hy (Or.inl h))
  have nz : q.eval z ≠ 0 := fun h => hy (Or.inr ⟨z, Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hq).mpr h), rfl⟩)
  let w : ℂ := p.eval z / q.eval z
  have hw : R ↑z = (w : Y) := (eq z).trans (ite_eq_right nz)
  apply (inCharts (p := (z : Y)) (q := (w : Y)) (f := R) (mem_chart_source _ _)
    (by rw [hw]; exact mem_chart_source _ _)).mpr
  refine ⟨hc.continuousAt, ?_⟩
  rw [chart_coe, chart_coe, south_coe]
  apply (p.differentiableAt.div q.differentiableAt nz).congr_of_eventuallyEq
  filter_upwards [q.differentiable.continuous.continuousAt.eventually_ne nz] with t ht
  change south (R (t : Y)) = p.eval t / q.eval t
  rw [eq, ite_eq_right ht, south_coe]

end Thurston
