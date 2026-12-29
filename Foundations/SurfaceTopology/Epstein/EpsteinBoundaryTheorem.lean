/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinBoundaryOpen
public import Foundations.SurfaceTopology.Epstein.EpsteinAmbient

/-! # Epstein's disk and ambient-isotopy theorems for surfaces with boundary.

The embedded curves are in the interior. The homotopy may run through the
boundary. The ambient isotopy has compact support contained in the interior,
so fixes an open neighborhood of the entire boundary pointwise.
-/
@[expose] public section
open Surface.Annulus
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] {B : Set S}
variable [ChartedSpace Plane ↥(Bᶜ)]

/-- Epstein 1.7 with boundary: a nullhomotopic embedded interior circle
bounds a disk entirely in the interior. The contracting homotopy is
allowed to meet the boundary. -/
theorem theorem_1_7_with_boundary (hB : BoundaryCharts B)
    {f : C(Circle,S)} (hf : IsEmbedding f) (fi : ∀ z, f z ∈ Bᶜ)
    {x : S} (hom : f.Homotopic (.const Circle x)) :
    BoundsDiskRel B (range f) := by
  obtain ⟨H⟩ := hom
  have k : IsCompact (range H) := isCompact_range H.continuous
  have cl : IsClosed (range f) := (isCompact_range f.continuous).isClosed
  have d : Disjoint (range f) B := by
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩
    exact fi z
  obtain ⟨j,cj,fix,inside,_⟩ := hB.push_compact k cl d
  let u : C(Circle,↥(Bᶜ)) := ⟨fun z => ⟨f z,fi z⟩,f.continuous.subtype_mk _⟩
  have ux : j x ∈ Bᶜ := inside ⟨(1,1),H.apply_one 1⟩
  let y : ↥(Bᶜ) := ⟨j x,ux⟩
  have hu : IsEmbedding u := IsEmbedding.of_comp (f := u) (g := Subtype.val)
    u.continuous continuous_subtypeVal hf
  have hom' : u.Homotopic (.const Circle y) := by
    refine ⟨⟨⟨fun z => ⟨j (H z),inside (mem_range_self _)⟩,
      (cj.comp H.continuous).subtype_mk _⟩,?_ ,?_⟩⟩
    · intro z
      apply Subtype.ext
      change j (H (0,z)) = f z
      rw [H.apply_zero,fix _ (mem_range_self _)]
    · intro z
      apply Subtype.ext
      change j (H (1,z)) = j x
      rw [H.apply_one]
      rfl
  have b := (theorem_1_7_circle hu hom').rel (P := B) (Subset.refl Bᶜ)
  have eq : Subtype.val '' range u = range f := by rw [← range_comp]; rfl
  rwa [eq] at b

/-- Epstein 2.1 in the genuine ambient-isotopy formulation for orientable
surfaces with boundary, including noncompact boundary and surfaces of
infinite type. -/
theorem baer_epstein_ambient_with_boundary [SecondCountableTopology S]
    [OrientedSurface ↥(Bᶜ)] (hB : BoundaryCharts B)
    {f g : C(Circle,S)} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (fi : ∀ z, f z ∈ Bᶜ) (gi : ∀ z, g z ∈ Bᶜ)
    (hom : f.Homotopic g) (nd : ¬ BoundsDisk (range f)) :
    ∃ (K : Set S) (H : (I × S) ≃ₜ (I × S)), IsCompact K ∧ Disjoint K B ∧
      (∀ t x, (H (t,x)).1 = t) ∧ (∀ x, H (0,x) = (0,x)) ∧
      (∀ z : Circle, H (1,f z) = (1,g z)) ∧
      ∀ t x, x ∉ K → H (t,x) = (t,x) := by
  obtain ⟨K,k,d,a,i,e⟩ := baer_epstein_with_boundary hB hf hg fi gi hom nd
  obtain ⟨H,l,s,b,fixed⟩ := ambient_track k i
  exact ⟨K,H,k,d,l,s,fun z => by rw [b,e],fixed⟩

/-- Disjoint freely homotopic essential interior circles cobound an
embedded closed annulus disjoint from the whole boundary. -/
theorem _root_.Surface.Annulus.exact_annulus_with_boundary [SecondCountableTopology S]
    [OrientedSurface ↥(Bᶜ)] (hB : BoundaryCharts B)
    {f g : C(Circle,S)} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (fi : ∀ z, f z ∈ Bᶜ) (gi : ∀ z, g z ∈ Bᶜ)
    (hom : f.Homotopic g) (dis : Disjoint (range f) (range g))
    (nd : ¬ BoundsDisk (range g)) :
    ∃ (A : Set S) (e : Circle × I ≃ₜ A), annulusLevel e 0 = range g ∧
      annulusLevel e 1 = range f ∧ Disjoint A B := by
  let u : C(Circle,↥(Bᶜ)) := ⟨fun z => ⟨f z,fi z⟩,f.continuous.subtype_mk _⟩
  let v : C(Circle,↥(Bᶜ)) := ⟨fun z => ⟨g z,gi z⟩,g.continuous.subtype_mk _⟩
  have hu : IsEmbedding u := IsEmbedding.of_comp (f := u) (g := Subtype.val)
    u.continuous continuous_subtypeVal hf
  have hv : IsEmbedding v := IsEmbedding.of_comp (f := v) (g := Subtype.val)
    v.continuous continuous_subtypeVal hg
  have off : Disjoint (range (u ∘ turn)) (range (v ∘ turn)) := by
    rw [circle_trace,circle_trace]
    apply disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,h⟩
    exact disjoint_left.mp dis (mem_range_self a) ⟨b,congrArg Subtype.val h⟩
  have n : ¬ BoundsDisk (range (v ∘ turn)) := by
    rw [circle_trace]
    intro d
    apply nd
    obtain ⟨k,i,e,_⟩ := d.rel (P := B) (Subset.refl Bᶜ)
    exact ⟨k,i,e.trans (by rw [← range_comp]; rfl)⟩
  have m := circle_move (hB.interior_homotopic fi gi hom)
  obtain ⟨A,e,l,r⟩ := Surface.Annulus.exact_annulus (circle_simple hu) (circle_simple hv)
    (free_iff.mpr (Or.inl m)) off n
  let j := e.trans (hB.closed.isOpen_compl.isOpenEmbedding_subtypeVal.isEmbedding.homeomorphImage A)
  have eq (t : I) : annulusLevel j t = Subtype.val '' annulusLevel e t := by
    unfold annulusLevel
    rw [← range_comp]
    rfl
  refine ⟨_,j,?_,?_,?_⟩
  · rw [eq,l,circle_trace,← range_comp]; rfl
  · rw [eq,r,circle_trace,← range_comp]; rfl
  · apply disjoint_left.mpr
    rintro _ ⟨a,_,rfl⟩
    exact a.property

end Surface.Epstein
end
