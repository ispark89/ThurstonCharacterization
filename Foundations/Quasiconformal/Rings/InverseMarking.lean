/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Distortion

@[expose] public section
open Surface Surface.FiniteType
/-! # Inverting a change of marking

Compare the two positive markings into the second surface in one
coordinate. Transport that comparison to the first surface using the
inverse change of marking. -/

open Surface Thurston Set Filter Topology
noncomputable section
namespace Quasiconformal.Rings
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted

/-- Both the orientation and relative isotopy conditions pass to the inverse. -/
theorem inverse_marking (M N : MarkedRiemannSurface S P) (g : M.X ≃ₜ N.X)
    (orient : IsOrientationPreservingMarking (M.f.trans g))
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P) :
    IsOrientationPreservingMarking (N.f.trans g.symm) ∧
    SurfaceIsotopicRel (N.f.trans g.symm).toContinuousMap M.f.toContinuousMap P := by
  constructor
  · apply (marking_iff _).mpr
    intro b hb
    apply (orientedChart_iff _).mpr
    intro k hk x hx bx
    let d := (N.f.trans g.symm).trans M.f.symm
    let a := chartAt ℂ (N.f x)
    have ax : N.f x ∈ a.source := mem_chart_source _ _
    have eq (y) : M.f (d y) = g.symm (N.f y) := M.f.apply_symm_apply _
    have eg (y) : g (M.f (d y)) = N.f y := (congrArg g (eq y)).trans (g.apply_symm_apply _)
    have n := (marking_iff _).mp N.orientation a (chart_mem_atlas _ _)
    have m := (marking_iff _).mp M.orientation b hb
    have gm := (marking_iff _).mp orient a (chart_mem_atlas _ _)
    have ag : g (M.f (d x)) ∈ a.source := by rwa [eg]
    have bm : M.f (d x) ∈ b.source := by rw [eq]; exact bx.2
    have first := (orientedChart_iff _).mp gm (chartAt Plane (d x))
      (chart_mem_atlas _ _) (d x) (mem_chart_source _ _) ⟨trivial,ag⟩
    have second := (orientedChart_iff _).mp m (chartAt Plane (d x))
      (chart_mem_atlas _ _) (d x) (mem_chart_source _ _) ⟨trivial,bm⟩
    apply ((orientedChart_iff _).mp n k hk x hx ⟨trivial,ax⟩).trans
    apply ((first.symm.trans second).chart d.toOpenPartialHomeomorph (q := x) trivial rfl).congr
    · exact Eventually.of_forall fun y => congrArg a (eg y)
    · exact Eventually.of_forall fun y => congrArg b (eq y)
  · have h := iso.postcomp g.symm
    have eq : g.symm.toContinuousMap.comp (M.f.trans g).toContinuousMap =
        M.f.toContinuousMap := by
      ext x
      exact g.symm_apply_apply (M.f x)
    rw [eq] at h
    obtain ⟨H,hH⟩ := h
    exact ⟨H.symm,fun t => hH (unitInterval.symm t)⟩

end Quasiconformal.Rings
end
