/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Distortion
@[expose] public section
/-! ## Sphere markings and motion germs before choosing Teichmüller charts -/
open Surface Thurston Thurston.Sphere Filter Topology
open scoped Manifold ContDiff Thurston.Sphere

namespace Surface
variable {S T : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
  [ConnectedSpace T] [ChartedSpace Plane T] [OrientedSurface T] [CompactSpace T]

section Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A positive marking, with no choice of labels or normalization. -/
abbrev SphereMarking (X : Type) [TopologicalSpace X] [ChartedSpace Plane X] :=
  {a : X ≃ₜ Y // PositiveMarking a}

/-- A holomorphic motion germ. Every point moves holomorphically on one
common neighborhood of the parameter, and every slice is a homeomorphism. -/
def SphereMotionAt (t : E) (a : E → SphereMarking S) : Prop :=
  ∀ᶠ z in 𝓝 t, ∀ x : S, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) (fun w => (a w).val x) z

noncomputable def markedPoint (F : ThurstonMap S) (a : SphereMarking S) :
    TeichmullerSpace S F.P := TeichmullerSpace.mk (a.property.marked F.P)

end Families
end Surface
