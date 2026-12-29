/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.SkeletonFaces
public import Foundations.SurfaceTopology.Disk.VertexCorrection
public import Foundations.SurfaceTopology.Disk.MarkedSphereCells
public import Foundations.TeichmullerSpaces.Gardiner.RelativeLimit

@[expose] public section
open Set Surface Surface.Disk Surface.Isotopy Topology
noncomputable section
namespace Surface.Isotopy

variable {S : Type} [TopologicalSpace S] [T2Space S] {P : Set S}

/-- The precise remaining local edge input: relative correction of the
embedded skeleton pointwise while keeping one anchor in each face.
Only this correction and the cellular decomposition are inputs; cell
preservation and fixed overlaps are no longer additional hypotheses. -/
theorem identity_neighborhood_of_skeleton_correction {ι : Type} [Finite ι]
    (D : ι → IsotopyCell S)
    (cover : ∀ x : S, ∃ i, x ∈ (D i).A)
    (overlap : ∀ i j, i ≠ j →
      (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A)
    (cellmark : ∀ i (x : (D i).A), x.val ∈ P →
      x.val ∈ frontier (D i).A ∨ (D i).e.symm x = diskCenter)
    (U : Set C(S,S)) (nh : U ∈ 𝓝 (Homeomorph.refl S).toContinuousMap)
    (correct : ∀ u : S ≃ₜ S, u.toContinuousMap ∈ U → (∀ x ∈ P, u x = x) →
      ∃ h : S ≃ₜ S, SurfaceIsotopicRel u.toContinuousMap h.toContinuousMap P ∧
        (∀ i x, x ∈ frontier (D i).A → h x = x) ∧
        (∀ i, h ((D i).e diskCenter).val ∈ interior (D i).A) ∧
        (∀ x ∈ P, h x = x)) :
    IdentityIsotopyNeighborhood S P := by
  refine ⟨U,nh,?_⟩
  intro u hu marks
  obtain ⟨h,iso,fix,anchor,hm⟩ := correct u hu marks
  obtain ⟨H,hH⟩ := isotopic_of_fixed_cellular_skeleton D h cover overlap fix anchor hm cellmark
  exact iso.trans ⟨H.symm,fun t => hH (unitInterval.symm t)⟩

end Surface.Isotopy
end
