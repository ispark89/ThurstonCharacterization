/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.SphereAnnulus
public import Foundations.SurfaceTopology.Separation.SphereSchoenflies
public import Foundations.SurfaceTopology.Isotopy.AvoidingIsotopy
public import Foundations.SurfaceTopology.Isotopy.RoundPair
public import Foundations.SurfaceTopology.Annulus.AnnulusCollars

@[expose] public section
open Surface.Annulus Surface.Bigon Surface.Isotopy Surface.Separation
/-! # Relative ambient isotopy for disjoint freely homotopic circles

The disjoint case uses the closed annulus constructed in SphereAnnulus.
We also record the common-poles argument for separated outer regions
and a version with preassigned rectangles.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Curves
open Pants

variable {C D P : Set Y} {f g : ℝ → Y}

theorem _root_.Surface.Annulus.OuterSides.isotopic {p q : Y} (h : OuterSides P C D p q) (fin : P.Finite)
    (ec : EssentialCurve P C) (ed : EssentialCurve P D) :
    CurveIsotopic P C D := by
  have l : p ∈ side C p := mem_connectedComponentIn (away ec h.left)
  have r : q ∈ side D q := mem_connectedComponentIn (away ed h.right)
  have ne : p ≠ q := fun e => disjoint_left.mp h.apart l (e.symm ▸ r)
  have sep : q ∉ side C p := disjoint_right.mp h.apart r
  have sep' : q ∉ side D p := by
    intro m
    exact disjoint_left.mp h.apart l
      (by rw [← show side D p = side D q from connectedComponentIn_eq m]
          exact mem_connectedComponentIn (away ed h.left))
  exact h.promote fin ec ed (round_pair_isotopic ne
    (round_sphere_poles ec.1 (away ec h.left) (away ec h.right) sep)
    (round_sphere_poles ed.1 (away ed h.left) (away ed h.right) sep'))

/-- Disjoint case of the Baer–Epstein theorem for essential curves on
the finite-marked sphere, with no annulus, regularity or chart hypothesis. -/
theorem Free.isotopic_of_disjoint (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f))
    (dis : Disjoint (range f) (range g)) :
    CurveIsotopic P (range f) (range g) := by
  exact h.disjoint_isotopy_via_annulus hf hg fin ef dis

/-- The construction by gluing two rectangular Jordan disks needs no
additional collar or avoidance hypothesis. -/
theorem Free.rectangular_isotopy (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f))
    (u v : ContinuousMap (I × I) Y) (hu : Injective u) (hv : Injective v)
    (seam : ∀ x y : I × I, u x = v y ↔ x = y ∧ (x.1 = 0 ∨ x.1 = 1))
    (left : range f = joinedLevel u v 0) (right : range g = joinedLevel u v 1) :
    CurveIsotopic P (range f) (range g) :=
  h.isotopic_of_two_rectangles hf hg fin ef (fun hc => round_sphere_circle hc)
    u v hu hv seam left right

section
variable {S : Type} [TopologicalSpace S] [T2Space S] {Q : Set S} {u v : ℝ → S}
omit [T2Space S] in
theorem Free.map_homeo (h : Free Q u v) (e : S ≃ₜ Y) :
    Free (e '' Q) (e ∘ u) (e ∘ v) := by
  obtain ⟨ε,hε,H,av,loop,start,last⟩ := h
  exact ⟨ε,hε,⟨e ∘ H,e.continuous.comp H.continuous⟩,
    fun z m => av z (e.injective.mem_set_image.mp m),fun t => congrArg e (loop t),
    fun s => congrArg e (start s),fun s => congrArg e (last s)⟩

omit [T2Space S] in
theorem Simple.map_homeo (h : Simple u) (e : S ≃ₜ Y) : Simple (e ∘ u) :=
  ⟨e.continuous.comp h.cont,h.period.comp e,fun s t k => h.inj s t (e.injective k)⟩

omit [T2Space S] in
theorem Free.sphere_disjoint (h : Free Q u v) (sphere : S ≃ₜ Y) (hu : Simple u) (hv : Simple v)
    (fin : Q.Finite) (eu : EssentialCurve Q (range u))
    (dis : Disjoint (range u) (range v)) :
    CurveIsotopic Q (range u) (range v) := by
  apply (CurveIsotopic.image_iff sphere rfl).mp
  rw [← range_comp,← range_comp]
  exact (h.map_homeo sphere).isotopic_of_disjoint (hu.map_homeo sphere) (hv.map_homeo sphere)
    (fin.image sphere) (by rw [range_comp]; exact eu.image sphere rfl)
    (by rw [range_comp,range_comp]; exact Set.disjoint_image_of_injective sphere.injective dis)

end
end Surface.Curves
end
