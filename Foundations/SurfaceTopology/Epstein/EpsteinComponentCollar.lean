/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinAtlas
public import Foundations.SurfaceTopology.Epstein.EpsteinPlanarCollar

/-!
# Transporting a bicollar through a cut

Shrink the collar to the open exterior of the band, where the quotient
is an open embedding. The whole collar belongs to the path component
of any point of its central circle.
-/

@[expose] public section
open Surface.Annulus
open Set Function Topology Surface Thurston
noncomputable section
namespace Surface
open Surface.Curves
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

theorem _root_.Surface.Annulus.Bicollar.map_injective {C : Set S} (b : Bicollar C) {j : S → T}
    (cj : Continuous j) (ij : Injective j) : Bicollar (j '' C) := by
  obtain ⟨f,inj,eq⟩ := b
  refine ⟨⟨j ∘ f,cj.comp f.continuous⟩,ij.comp inj,?_⟩
  rw [← eq,← range_comp]
  rfl

theorem _root_.Surface.Annulus.Bicollar.in_component {x : S} {C : Set ↥(pathComponent x)}
    (b : Bicollar (Subtype.val '' C)) (m : x ∈ Subtype.val '' C) : Bicollar C := by
  obtain ⟨f,inj,eq⟩ := b
  obtain ⟨z,hz⟩ := eq.symm.subset m
  have sub (w : Circle × ℝ) : f w ∈ pathComponent x := by
    have h : Joined (f (z,0)) (f w) := (PathConnectedSpace.joined _ _).map f.continuous
    rw [show f (z,0) = x from hz] at h
    exact h
  let a : C(Circle × ℝ,pathComponent x) := ⟨fun w => ⟨f w,sub w⟩,f.continuous.subtype_mk _⟩
  refine ⟨a,fun _ _ h => inj (congrArg Subtype.val h),?_⟩
  apply Subtype.val_injective.image_injective
  rw [← range_comp]
  exact eq

namespace Epstein.Cut

theorem component_bicollar [T2Space S] (D : Cut S) {g : ℝ → S}
    (out : Disjoint (range D.b) (range g)) (b : Bicollar (range g))
    {u : ℝ → pathComponent (D.beta out 0)} (e : Subtype.val ∘ u = D.beta out) :
    Bicollar (range u) := by
  let v : ℝ → ↥((range D.b)ᶜ) := fun t => ⟨g t,disjoint_right.mp out (mem_range_self _)⟩
  have op := (isCompact_range D.b.continuous).isClosed.isOpen_compl
  have bv : Bicollar (range v) := bicollar_pullback op.isOpenEmbedding_subtypeVal
    (by rw [← range_comp]; exact b)
  apply Bicollar.in_component
  · rw [← range_comp,e]
    have h := bv.map_injective D.exterior_embedding.continuous D.exterior_embedding.injective
    rw [← range_comp] at h
    exact h
  · rw [← range_comp,e]; exact mem_range_self 0

end Epstein.Cut
end Surface
end
open Surface.Epstein
#print axioms Cut.component_bicollar
