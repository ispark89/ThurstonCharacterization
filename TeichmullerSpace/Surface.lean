/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section
open Topology
namespace Surface
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev PuncturedPlane := {x : Plane // x ≠ 0}

def IsOrientationPreserving (f : OpenPartialHomeomorph Plane Plane) : Prop :=
  ∀ p ∈ f.source, ∃ U ∈ 𝓝 p, U ⊆ f.source ∧
    ∃ H : ContinuousMap (unitInterval × ↥(U \ {p})) PuncturedPlane,
      ∀ x : ↥(U \ {p}), (H (0, x) : Plane) = x.val - p ∧
        (H (1, x) : Plane) = f x.val - f p

class OrientedSurface (S : Type*) [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace Plane S] : Prop where
  compatible : ∀ c₁ ∈ atlas Plane S, ∀ c₂ ∈ atlas Plane S,
    IsOrientationPreserving (c₁.symm.trans c₂)
end Surface
