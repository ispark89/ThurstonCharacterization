/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.FiniteDiskIsotopy
public import Foundations.TeichmullerSpaces.Gardiner.RelativeLimit

@[expose] public section
open Set Surface Surface.Disk Surface.Isotopy Topology
noncomputable section
namespace Surface.Isotopy
variable {S : Type} [TopologicalSpace S] [T2Space S] {P : Set S}

/-- A finite marked cellular decomposition and a relative correction
of sufficiently small homeomorphisms to cellular ones suffice for
the identity isotopy neighborhood. The correction input is explicit:
this theorem does not assert the existence of the decomposition or
of the correction. -/
theorem identity_neighborhood_of_cellular_correction {ι : Type} [Finite ι]
    (D : ι → IsotopyCell S)
    (cover : ∀ x : S, ∃ i, x ∈ (D i).A)
    (cellmark : ∀ i (x : (D i).A), x.val ∈ P →
      x.val ∈ frontier (D i).A ∨ (D i).e.symm x = diskCenter)
    (U : Set C(S,S)) (nh : U ∈ 𝓝 (Homeomorph.refl S).toContinuousMap)
    (correct : ∀ u : S ≃ₜ S, u.toContinuousMap ∈ U → (∀ x ∈ P, u x = x) →
      ∃ h : S ≃ₜ S, SurfaceIsotopicRel u.toContinuousMap h.toContinuousMap P ∧
        (∀ i, h '' (D i).A = (D i).A) ∧
        (∀ i x, x ∈ frontier (D i).A → h x = x) ∧
        (∀ i j, i ≠ j → ∀ x, x ∈ (D i).A → x ∈ (D j).A → h x = x) ∧
        (∀ x ∈ P, h x = x)) :
    IdentityIsotopyNeighborhood S P := by
  refine ⟨U,nh,?_⟩
  intro u hu marks
  obtain ⟨h,iso,pres,bd,overlap,fix⟩ := correct u hu marks
  obtain ⟨F,hF⟩ := finite_disk_restrictions_isotopic D h cover pres bd overlap fix cellmark
  exact iso.trans ⟨F.symm,fun t => hF (unitInterval.symm t)⟩

end Surface.Isotopy
end
