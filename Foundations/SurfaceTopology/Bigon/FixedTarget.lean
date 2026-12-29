/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Intersection.SpherePosition
public import Foundations.SurfaceTopology.Intersection.CrossingParity

@[expose] public section
open HyperbolicSurface.Representatives Surface.Intersection Surface.Curves
/-! # Minimizing transverse intersections with a prescribed second curve

Transport both transverse representatives by the inverse of the
second ambient isotopy. This keeps the target parametrization fixed
throughout minimization. Reversing the first parametrization if
necessary gives an oriented homotopy to that target.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Bigon

variable {P : Set Y} {f g u : ℝ → Y}

/-- A reduced pair has at least four crossings by parity. -/
theorem ReducedPair.four_le (h : ReducedPair P f g) :
    4 ≤ (range f ∩ range g).ncard := by
  obtain ⟨n,hn⟩ := h.cross.even h.first.circle h.second.circle
  have := h.many
  omega

/-- A change of parametrization of the first curve preserves the
conditions for minimality. -/
theorem ReducedPair.reparam_first (h : ReducedPair P f g) (hu : Simple u)
    (eq : range u = range f) (mv : Move P u g) : ReducedPair P u g := by
  refine ⟨hu,h.second,?_,free_iff.mpr (Or.inl mv),?_,?_,?_,?_⟩
  · rw [eq]; exact h.essential
  · rw [eq]; exact h.cross
  · rw [eq]; exact h.many
  · rw [eq]; exact h.split
  · rw [eq]; exact h.minimal

/-- Place the first curve transversely to the prescribed target. -/
theorem transverse_to_fixed (fin : P.Finite) {C D : Set Y}
    (ec : EssentialCurve P C) (ed : EssentialCurve P D) :
    ∃ E, CurveIsotopic P C E ∧ CrossesLocally E D := by
  obtain ⟨E,F,a,⟨d,hd,de⟩,c⟩ := transverse_representatives fin ec ed
  have back : CurveIsotopic P (d ⁻¹' E) E := ⟨d,hd,image_preimage_eq E d.surjective⟩
  have tr := c.preimage d
  rw [← de,preimage_image_eq _ d.injective] at tr
  exact ⟨_,a.trans back.symm,tr⟩

/-- Either the two curves are isotopic or minimizing against the fixed
target gives a reduced pair with an orientation-preserving homotopy of
the chosen parametrizations. -/
theorem _root_.Surface.Curves.Free.fixed_target_reduction (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f)) :
    CurveIsotopic P (range f) (range g) ∨
    ∃ u, CurveIsotopic P (range f) (range u) ∧ ReducedPair P u g ∧ Move P u g := by
  have eg := h.essential ⟨Homeomorph.refl _⟩ fin hf hg ef
  obtain ⟨E,a,c⟩ := transverse_to_fixed fin ef eg
  let e := (a.essential ef).1.some.symm
  have hv := walk_simple e
  rw [← walk_range e] at a c
  have h' := h.change_curves hf hg hv hg a (CurveIsotopic.refl _ _)
  rcases h'.reduce_transverse hv hg fin (a.essential ef) c with iso|⟨u,b,r⟩
  · exact Or.inl (a.trans iso)
  right
  rcases free_iff.mp (r.free.symm r.first.period hg.period) with mv|mv
  · exact ⟨u,a.trans b,r,mv.symm⟩
  let w (t : ℝ) := u (-t)
  have hw : Simple w := by
    refine ⟨r.first.cont.comp continuous_id.neg,period_rev r.first.period,?_⟩
    intro s t eq
    obtain ⟨n,hn⟩ := r.first.inj (-s) (-t) eq
    exact ⟨-n,by push_cast; linarith⟩
  have ew : range w = range u := by
    refine Subset.antisymm (by rintro _ ⟨s,rfl⟩; exact mem_range_self _) ?_
    rintro _ ⟨s,rfl⟩
    exact ⟨-s,by simp [w]⟩
  exact ⟨w,by rw [ew]; exact a.trans b,r.reparam_first hw ew mv.symm,mv.symm⟩

end Surface.Bigon
end
