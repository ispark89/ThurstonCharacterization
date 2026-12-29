/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPlacement
public import Foundations.SurfaceTopology.Epstein.EpsteinFew
public import Foundations.SurfaceTopology.Epstein.EpsteinSupport
public import Foundations.SurfaceTopology.Epstein.EpsteinPlanarCollar

/-!
# Epstein's disjoint lemma on open subsets of a sphere

A spherical embedding of the component gives the disk step even when
the omitted set is infinite. Pole separation follows on the original
surface without orienting it. The model itself is also constructed for
sides with at most two omitted points.
-/
@[expose] public section
open Surface.Annulus Surface.Bigon
open Set Function Topology Surface Thurston Thurston.Sphere
open scoped unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  {j : S → Y} {f g : ℝ → S}

namespace Cut
variable (D : Cut S)

theorem poles_apart (cj : Continuous j) (ij : Injective j) :
    ¬ Joined (D.cap false) (D.cap true) := by
  intro e
  obtain ⟨i,h⟩ := D.component_side cj ij (D.cap false)
  have a := D.pole_of_side cj ij h (mem_pathComponent_self _)
  have b := D.pole_of_side cj ij h (l:=true) e
  exact Bool.false_ne_true (a.trans b.symm)

variable [ConnectedSpace S]

/-- Only the side of the cut containing β enters the model condition.
There is no finiteness assumption on the omissions on the opposite side. -/
theorem model_beta_side (cj : Continuous j) (ij : Injective j)
    (out : Disjoint (range D.b) (range g))
    {i : Bool} (side : j (g 0) ∈ D.outer j i)
    (few : ∃ p q, D.outer j i ∩ (range j)ᶜ ⊆ {p,q}) :
    PlaneOrSphere (pathComponent (D.beta out 0)) := by
  obtain ⟨k,h,hk,b⟩ := D.place_side cj ij (D.liftOff out 0) side
  obtain ⟨p,q,t⟩ := few
  refine model_few_omissions hk ⟨h p,h q,b.surjOn.trans ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rcases t hz with a|a
  · exact Or.inl (congrArg h a)
  · exact Or.inr (congrArg h a)

theorem model_of_small_sides (cj : Continuous j) (ij : Injective j)
    (few : ∀ i, ∃ p q, D.outer j i ∩ (range j)ᶜ ⊆ {p,q})
    (x : D.caps.Space) : PlaneOrSphere (pathComponent x) := by
  obtain ⟨i,k,h,hk,s⟩ := D.place_component cj ij x
  obtain ⟨p,q,t⟩ := few i
  refine model_few_omissions hk ⟨h p,h q,s.trans ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rcases t hz with a|a
  · exact Or.inl (congrArg h a)
  · exact Or.inr (congrArg h a)

/-- The actual spherical model when the ambient surface is a sphere. -/
theorem sphere_component (s : S ≃ₜ Y) (x : D.caps.Space) :
    Nonempty (↥(pathComponent x) ≃ₜ Y) := by
  obtain ⟨i,k,h,hk,m⟩ := D.place_component s.continuous s.injective x
  have sur : Surjective k := by
    intro z
    by_contra n
    obtain ⟨w,⟨_,nw⟩,_⟩ := m n
    exact nw (s.surjective w)
  exact ⟨(hk.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr sur.range_eq)).trans (Homeomorph.Set.univ _)⟩

theorem disk_of_planar (cj : Continuous j) (ij : Injective j)
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (core : D.level mid = range f) (out : Disjoint (range D.b) (range g)) :
    BoundsDisk (range (D.beta out)) := by
  obtain ⟨_,k,_,hk,_⟩ := D.place_component cj ij (D.beta out 0)
  exact D.planar_disk_step hf hg free core out hk.isEmbedding

theorem exact_planar (cj : Continuous j) (ij : Injective j)
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (core : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (essential : ¬ BoundsDisk (range g)) : Exact f g := by
  obtain ⟨k,ki,kb⟩ := D.disk_of_planar cj ij hf hg free core out
  obtain ⟨i,hi,one⟩ := D.one_of_separated out essential (D.poles_apart cj ij) ki kb
  exact D.one_cap hg core out essential ki kb hi one
end Cut

theorem planar_annulus [ConnectedSpace S] (hj : IsOpenEmbedding j)
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (dis : Disjoint (range f) (range g)) (essential : ¬ BoundsDisk (range g)) :
    Cut.Exact f g ∧ CurveIsotopic ∅ (range f) (range g) := by
  have cl := (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace).isClosed
  obtain ⟨D,core,out⟩ := Cut.avoiding_planar hj hf.circle cl dis
  have ann := D.exact_planar hj.continuous hj.injective hf hg free core out essential
  refine ⟨ann,?_⟩
  obtain ⟨W,e,l,r⟩ := ann
  have h := surface_annulus_boundary_isotopic_general e isClosed_empty (disjoint_empty _)
  rw [l,r] at h
  exact h.symm
end Surface.Epstein
end
