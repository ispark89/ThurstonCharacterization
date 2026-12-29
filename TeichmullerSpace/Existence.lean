/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.PullbackAtlas

@[expose] public section

/-! # Existence and uniqueness of the Thurston pullback on marked surfaces -/
open Surface Topology Set
open scoped Manifold ContDiff
namespace Thurston.ThurstonMap

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  (F : ThurstonMap S) {P : Set S}

/-- Pull back a marked complex structure, with any specified output set Q
of marked points. The same construction applies before and after forgetting. -/
theorem pullStructure (M : MarkedRiemannSurface S P) (Q : Set S) :
    ∃ N : MarkedRiemannSurface S Q,
      letI := M.topology
      letI := M.charted
      letI := N.topology
      letI := N.charted
      ∃ g : N.X → M.X, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
        ∀ x, g (N.f x) = M.f (F.f x) := by
  let := M.topology
  let := M.charted
  let := M.analytic
  let g : S → M.X := M.f ∘ F.f
  have cg : Continuous g := M.f.continuous.comp F.continuous
  have fin : ∀ q, (g ⁻¹' {q}).Finite := by
    intro q
    apply (F.fiber_finite (M.f.symm q)).subset
    intro x hx
    exact M.f.injective ((show g x = q from hx).trans (M.f.apply_symm_apply q).symm)
  choose a hx ho ha using exists_adapted F M.f M.orientation
  let cs : ChartedSpace ℂ S :=
    { atlas := range a
      chartAt := a
      mem_chart_source := hx
      chart_mem_atlas := fun x => mem_range_self x }
  have cm : IsManifold 𝓘(ℂ) ω S := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    simpa only [mfld_simps] using
      ((ha x).transition cg fin (ha y)).contDiffOn_of_completeSpace (n := ω)
  have orient : IsOrientationPreservingMarking (Homeomorph.refl S) := by
    apply (marking_iff _).mpr
    rintro _ ⟨x, rfl⟩
    refine (orientedChart_iff _).mpr ?_
    intro b hb y hy h
    exact (orientedChart_iff _).mp (ho x) b hb y hy h.2
  have dg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    intro x
    have h : g x ∈ (chartAt ℂ (g x)).source := mem_chart_source _ _
    exact (inCharts (f := g) (p := x) (q := g x) (mem_chart_source _ _) h).mpr
      ⟨cg.continuousAt, (ha x x (hx x) (g x) h).differentiableAt⟩
  let N : MarkedRiemannSurface S Q :=
    { X := S
      f := Homeomorph.refl S
      orientation := orient }
  exact ⟨N, g, dg, fun _ => rfl⟩

theorem existsSource (M : MarkedRiemannSurface S P) :
    ∃ N, PullbackPair F.f M N := by
  obtain ⟨N, g, hg, eq⟩ := F.pullStructure M P
  let := N.topology
  let := M.topology
  exact ⟨N, N.f, g, ⟨ContinuousMap.HomotopyRel.refl N.f.toContinuousMap P,
    fun _ => N.f.isHomeomorph⟩, hg, eq⟩

variable [CompactSpace S]

/-- All inputs to the descent theorem have now been proved. -/
theorem data : PullbackData F.f F.P :=
  F.pullbackData F.existsSource (PullbackPair.uniqueSource F.fiber_finite)

/-- The Thurston pullback for the exact postcritical set. -/
noncomputable def sigma : TeichmullerSpace S F.P → TeichmullerSpace S F.P :=
  F.data.pullback

theorem sigma_graph (τ υ : TeichmullerSpace S F.P) :
    PullbackRel F.f τ υ ↔ F.sigma τ = υ := F.data.graph τ υ

theorem fixedPoint_iff_holomorphic :
    (∃ τ, Function.IsFixedPt F.sigma τ) ↔ HasHolomorphicRealization F.f F.P :=
  F.data.fixedPoint_iff

end Thurston.ThurstonMap
