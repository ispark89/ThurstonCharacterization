/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinUniversal
public import Foundations.SurfaceTopology.Epstein.EpsteinCountable
public import Foundations.SurfaceTopology.Epstein.EpsteinAtlas

@[expose] public section
/-! # The universal covering surface of each capped component -/
open Set Function Topology Surface
noncomputable section
namespace Surface.Epstein
open Surface.Curves

theorem exists_countable_universal (X : Type) [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace Plane X] [SecondCountableTopology X] :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : SimplyConnectedSpace E)
      (_ : ChartedSpace Plane E) (_ : SecondCountableTopology E) (p : E → X),
      IsCoveringMap p ∧ Surjective p := by
  obtain ⟨E,t,s,c,a,p,cov,hp⟩ := exists_universal X
  exact ⟨E,t,s,c,a,cover_secondCountable cov,p,cov,hp⟩

theorem Cut.exists_component_cover {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] [SecondCountableTopology S] (D : Cut S) (x : D.caps.Space) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : SimplyConnectedSpace E)
      (_ : ChartedSpace Plane E) (_ : SecondCountableTopology E) (p : E → pathComponent x),
      IsCoveringMap p ∧ Surjective p := by
  let := D.caps.hausdorff
  let := D.componentChartedSpace x
  have := D.component_secondCountable x
  have : PathConnectedSpace (pathComponent x) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  exact exists_countable_universal (pathComponent x)

end Surface.Epstein
end
open Surface.Epstein
#print axioms exists_countable_universal
#print axioms Cut.exists_component_cover
