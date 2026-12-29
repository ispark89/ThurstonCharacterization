/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothingPatches
public import Foundations.Quasiconformal.Weyl.JacobianSign

@[expose] public section
/-! # Orientation of corrections supported in a planar disk

A homeomorphism fixed outside a closed disk has a positive germ
somewhere in the exterior. Local constancy of the orientation on the
connected plane propagates that sign to the whole disk. -/
open Set Filter Topology Metric Thurston
namespace Teichmuller.Gardiner

/-- No differential or smallness condition is needed on the correction. -/
theorem sameOrientation_compact (g : ℂ ≃ₜ ℂ) {z : ℂ} {r : ℝ}
    (off : ∀ w ∉ closedBall z r, g w = w) (w : ℂ) : SameOrientation w id g := by
  obtain ⟨x,hx⟩ := (ne_univ_iff_exists_notMem _).mp (isCompact_closedBall z r).ne_univ
  have seed : SameOrientation x id g := by
    have refl : SameOrientation x (id : ℂ → ℂ) id :=
      ⟨fun _ => 0,Eventually.of_forall fun _ => ⟨continuousAt_const,by simp⟩⟩
    refine refl.congr .rfl ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    exact (off y hy).symm
  have cmp : SameOrientation x id g ↔ SameOrientation w id g :=
    isPreconnected_univ.induction₂ (fun u v : ℂ => SameOrientation u id g ↔ SameOrientation v id g)
      (fun _ hu => (Surface.Weyl.orientation_local isOpen_univ g.continuous.continuousOn
        g.injective.injOn (fun {_} os _ => g.isOpenMap _ os) hu).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (mem_univ x) (mem_univ w)
  exact cmp.mp seed

/-- A disk-supported correction preserves the source and orientation
conditions needed to apply the planar smoothing step again. -/
theorem positive_precompose {e : OpenPartialHomeomorph ℂ ℂ} {z : ℂ} {r : ℝ}
    (sub : closedBall z r ⊆ e.source)
    (pos : ∀ w ∈ closedBall z r, SameOrientation w id e)
    (g : ℂ ≃ₜ ℂ) (off : ∀ w ∉ closedBall z r, g w = w) :
    closedBall z r ⊆ (g.toOpenPartialHomeomorph.trans e).source ∧
    ∀ w ∈ closedBall z r, SameOrientation w id (g.toOpenPartialHomeomorph.trans e) := by
  have into : MapsTo g (closedBall z r) (closedBall z r) := by
    intro w hw
    by_contra h
    exact h ((g.injective (off (g w) h)).symm ▸ hw)
  refine ⟨fun _ hw => ⟨trivial,sub (into hw)⟩,fun w hw => ?_⟩
  exact (sameOrientation_compact g off w).trans
    ((pos _ (into hw)).chart g.toOpenPartialHomeomorph (mem_univ w) rfl)

end Teichmuller.Gardiner
end
