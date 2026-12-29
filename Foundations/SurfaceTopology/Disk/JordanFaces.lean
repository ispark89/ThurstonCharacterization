/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.AnnulusCells
public import Foundations.SurfaceTopology.Disk.FiniteDiskIsotopy
public import Foundations.SurfaceTopology.Disk.DiskIsotopy
@[expose] public section
open Set Surface Surface.Disk Surface.Separation Thurston Thurston.Sphere
noncomputable section
namespace Surface.Annulus
open Pants

theorem JordanFaces.cells {F : Set (Set Y)} (hf : JordanFaces F) :
    ∃ D : F → IsotopyCell Y, (∀ i, (D i).A = closure i.val) ∧
      (⋃ i, (D i).A) = (⋃ W ∈ F, closure W) ∧
      ∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A := by
  have one (i : F) : ∃ D : IsotopyCell Y, D.A = closure i.val := by
    obtain ⟨op,con,hc⟩ := hf.2.1 i.val i.property
    obtain ⟨p,hp⟩ := con.nonempty
    have away : i.val ⊆ (frontier i.val)ᶜ := fun _ h b => b.2 (op.interior_eq.symm ▸ h)
    have eq : side (frontier i.val) p = i.val := by
      refine Subset.antisymm ?_ (con.isPreconnected.subset_connectedComponentIn hp away)
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset op
        ⟨p,mem_connectedComponentIn (away hp),hp⟩ ?_
      rintro z ⟨cl,zs⟩
      by_contra outside
      exact side_sub _ _ zs ⟨cl,fun h => outside (interior_subset h)⟩
    obtain ⟨e,h⟩ := closed_jordan_disk hc (away hp)
    have bd : frontier (closure i.val) = frontier i.val := by
      rw [frontier,closure_closure,hf.regular i.property,op.frontier_eq]
    refine ⟨⟨closure i.val,e.trans (Homeomorph.setCongr (congrArg closure eq)),?_⟩,rfl⟩
    intro z
    rw [bd]
    exact h z
  choose D hd using one
  refine ⟨D,hd,?_,?_⟩
  · simp only [hd,iUnion_subtype]
  · intro i j ne
    rw [hd,hd]
    exact hf.overlap i.property j.property (fun e => ne (Subtype.ext e))
end Surface.Annulus
end
