/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinGerm
public import Foundations.SurfaceTopology.Curves.SimpleCurves

/-! # Local and global complementary sides of a simple closed curve -/
@[expose] public section
open Set Function Topology Surface Thurston
noncomputable section
namespace Surface.Curves
end Surface.Curves
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S]

abbrev Jordan (C : Set S) := Nonempty (C ≃ₜ Circle)

structure Split (C A B : Set S) : Prop where
  oa : IsOpen A
  ob : IsOpen B
  dis : Disjoint A B
  cover : A ∪ B = Cᶜ
  fa : frontier A = C
  fb : frontier B = C

def LocalSides (C : Set S) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃O⦄, O ∈ 𝓝 x →
    ∃ V A B : Set S, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ IsOpen A ∧ IsOpen B ∧
      IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧ A ∪ B = V \ C ∧
      V ∩ frontier A = V ∩ C ∧ V ∩ frontier B = V ∩ C

end Surface.Epstein
end
