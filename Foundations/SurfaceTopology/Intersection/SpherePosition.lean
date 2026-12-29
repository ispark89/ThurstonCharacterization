/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPosition
public import Foundations.SurfaceTopology.Bigon.BigonCriterion
public import Foundations.RiemannSurfaces.QuadraticDifferentials.CylinderSystems
public import Foundations.SurfaceTopology.Isotopy.RadialIsotopy
public import Foundations.SurfaceTopology.Intersection.RegularRadius
public import Foundations.SurfaceTopology.Intersection.RegularCrossing

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Surface.Isotopy Surface.Separation Surface.Curves
/-! # Transverse representatives on a finite-marked sphere -/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Intersection
variable {P C D : Set Y} {f g : ℝ → Y}

theorem _root_.Surface.Bigon.CrossesLocally.preimage {S : Type} [TopologicalSpace S] (h : CrossesLocally C D)
    (e : S ≃ₜ Y) : CrossesLocally (e ⁻¹' C) (e ⁻¹' D) := by
  intro x hx
  obtain ⟨a,src,center,l,r⟩ := h (e x) hx
  exact ⟨e.toOpenPartialHomeomorph.trans a,⟨trivial,src⟩,center,
    e.continuous.continuousAt.eventually l,e.continuous.continuousAt.eventually r⟩

theorem transverse_representatives (fin : P.Finite) (ec : EssentialCurve P C)
    (ed : EssentialCurve P D) :
    ∃ E F, CurveIsotopic P C E ∧ CurveIsotopic P D F ∧ CrossesLocally E F := by
  obtain ⟨e,round⟩ := round_sphere_circle ec.1
  by_cases eq : C = D
  · subst D
    have safe := (ec.image e rfl).2.1
    rw [round] at safe
    obtain ⟨a,b,_,ha,hb,iso⟩ := nearby_radii_closed (fin.image e).isClosed safe
    obtain ⟨r,ar,rs⟩ := exists_between ha
    let A := OnePoint.some '' Metric.sphere (0:ℂ) r
    have move : CurveIsotopic P C (e ⁻¹' A) := by
      apply (CurveIsotopic.image_iff e rfl).mp
      rw [image_preimage_eq _ e.surjective,round]
      exact iso r ⟨ar,rs.trans hb⟩
    refine ⟨C,_,CurveIsotopic.refl _ _,move,?_⟩
    intro x hx
    have xc := mem_image_of_mem e hx.1
    rw [round] at xc
    obtain ⟨z,hz,ez⟩ := xc
    have x' : e x ∈ A := hx.2
    rw [← ez] at x'
    have zr := OnePoint.coe_injective.mem_set_image.mp x'
    exact (rs.ne ((Metric.mem_sphere.mp zr).symm.trans (Metric.mem_sphere.mp hz))).elim
  obtain ⟨A,iso,cross⟩ := Surface.Epstein.transverse_position_rel
    (Surface.Annulus.bicollar_of_round e round) ed.1 eq fin.isClosed ec.2.1
  exact ⟨A,D,iso,CurveIsotopic.refl _ _,cross⟩

/-- The only remaining case has a minimal transverse representative,
more than two crossings, and a disconnected intersection of matching sides. -/
theorem _root_.Surface.Curves.Free.sphere_reduction (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f)) :
    CurveIsotopic P (range f) (range g) ∨
    ∃ u v, CurveIsotopic P (range f) (range u) ∧
      CurveIsotopic P (range g) (range v) ∧ ReducedPair P u v := by
  have eg := h.essential ⟨Homeomorph.refl _⟩ fin hf hg ef
  obtain ⟨E,F,a,b,c⟩ := transverse_representatives fin ef eg
  let e := (a.essential ef).1.some.symm
  let d := (b.essential eg).1.some.symm
  have hu := walk_simple e
  have hv := walk_simple d
  rw [← walk_range e] at a c
  rw [← walk_range d] at b c
  have h' := h.change_curves hf hg hu hv a b
  rcases h'.reduce_transverse hu hv fin (a.essential ef) c with iso|⟨u,t,red⟩
  · exact Or.inl ((a.trans iso).trans b.symm)
  · exact Or.inr ⟨_,_,a.trans t,b,red⟩

end Surface.Intersection
end
