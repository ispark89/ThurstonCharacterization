/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.AnnulusCells
public import Foundations.SurfaceTopology.Curves.RectangleEdges
public import Foundations.SurfaceTopology.Annulus.ParallelAnnulus
public import Foundations.SurfaceTopology.Annulus.AnnulusCollars

@[expose] public section
open Surface.Bigon Surface.Disk Surface.Separation Surface.Curves
/-! # A closed annulus with both boundary curves prescribed

The two Jordan disks are parametrized with identical boundary values
on the seams. Gluing them gives a homeomorphism of the annulus onto
the entire region between the two circles.
-/
open Set Function Surface Thurston Thurston.Sphere Topology Filter
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Annulus
open Pants
variable {C D P N U V : Set Y} {f : ℝ → Y} {α β : I → Y} {p : Y}

private theorem fill_rectangle {x y u v : Y} {l : Path x u} {r : Path y v}
    {a : Path x y} {c : Path u v} (il : Injective l) (ir : Injective r)
    (ia : Injective a) (ic : Injective c) (lr : Disjoint (range l) (range r))
    (lc : range l ∩ C = {x}) (rc : range r ∩ C = {y})
    (ld : range l ∩ D = {u}) (rd : range r ∩ D = {v})
    (ac : range a ⊆ C) (cd : range c ⊆ D) (apart : Disjoint C D)
    (op : IsOpen U) (conn : IsConnected U) (circ : Nonempty (↥(frontier U) ≃ₜ Circle))
    (bd : frontier U = (range l ∪ range r) ∪ (range a ∪ range c)) :
    ∃ F : ContinuousMap (I × I) Y, Injective F ∧ range F = closure U ∧
      (∀ t, F (0,t) = l t) ∧ (∀ t, F (1,t) = r t) ∧
      (∀ t, F (t,0) = a t) ∧ (∀ t, F (t,1) = c t) := by
  have hit {x u : Y} (m : Path x u) (im : Injective m)
      (h : range m ∩ C = {x}) (k : range m ∩ D = {u}) :
      ∀ t, m t ∈ range a ∪ range c → t = 0 ∨ t = 1 := by
    intro t mt
    rcases mt with p|q
    · exact Or.inl (im ((mem_singleton_iff.mp (h.subset ⟨mem_range_self _,ac p⟩)).trans
        m.source.symm))
    · exact Or.inr (im ((mem_singleton_iff.mp (k.subset ⟨mem_range_self _,cd q⟩)).trans
        m.target.symm))
  obtain ⟨cf,inj,im,L,R,A,B⟩ := rectangle_edges l.continuous r.continuous
    a.continuous c.continuous il ir ia ic (a.source.trans l.source.symm)
    (a.target.trans r.source.symm) (c.source.trans l.target.symm)
    (c.target.trans r.target.symm) lr (apart.mono ac cd) (hit l il lc ld) (hit r ir rc rd)
  obtain ⟨F,cF,iF,eF,eq⟩ := square_disk op conn circ cf inj (im.trans bd.symm)
  exact ⟨⟨F,cF⟩,iF,eF,fun t => (eq (show (0,t) ∈ squareBoundary from Or.inl rfl)).trans (L t),
    fun t => (eq (show (1,t) ∈ squareBoundary from Or.inr (Or.inl rfl))).trans (R t),
    fun t => (eq (show (t,0) ∈ squareBoundary from Or.inr (Or.inr (Or.inl rfl)))).trans (A t),
    fun t => (eq (show (t,1) ∈ squareBoundary from Or.inr (Or.inr (Or.inr rfl)))).trans (B t)⟩

theorem annulus_of_cells {x y u v : Y} {l : Path x u} {r : Path y v}
    {a b : Path x y} {c d : Path u v} (il : Injective l) (ir : Injective r)
    (ia : Injective a) (ib : Injective b) (ic : Injective c) (id' : Injective d)
    (lr : Disjoint (range l) (range r))
    (lc : range l ∩ C = {x}) (rc : range r ∩ C = {y})
    (ld : range l ∩ D = {u}) (rd : range r ∩ D = {v})
    (eqC : range a ∪ range b = C) (eqD : range c ∪ range d = D)
    (op : IsOpen U) (conn : IsConnected U) (circ : Nonempty (↥(frontier U) ≃ₜ Circle))
    (op' : IsOpen V) (conn' : IsConnected V) (circ' : Nonempty (↥(frontier V) ≃ₜ Circle))
    (bd : frontier U = (range l ∪ range r) ∪ (range a ∪ range c))
    (bd' : frontier V = (range l ∪ range r) ∪ (range b ∪ range d))
    (meet : closure U ∩ closure V = range l ∪ range r) (apart : Disjoint C D) :
    ∃ e : Circle × I ≃ₜ ↥(closure U ∪ closure V),
      C = annulusLevel e 0 ∧ D = annulusLevel e 1 := by
  obtain ⟨F,fi,rf,fl,fr,fa,fc⟩ := fill_rectangle il ir ia ic lr lc rc ld rd
    (subset_union_left.trans eqC.subset) (subset_union_left.trans eqD.subset)
    apart op conn circ bd
  obtain ⟨G,gi,rg,gl,gr,gb,gd⟩ := fill_rectangle il ir ib id' lr lc rc ld rd
    (subset_union_right.trans eqC.subset) (subset_union_right.trans eqD.subset)
    apart op' conn' circ' bd'
  have seam (s t : I × I) : F s = G t ↔ s = t ∧ (s.1 = 0 ∨ s.1 = 1) := by
    constructor
    · intro eq
      have m : F s ∈ closure U ∩ closure V :=
        ⟨rf.subset (mem_range_self s),rg.subset ⟨t,eq.symm⟩⟩
      rcases meet.subset m with ⟨z,h⟩|⟨z,h⟩
      · have fs := fi ((fl z).trans h)
        have gt := gi ((gl z).trans (h.trans eq))
        exact ⟨fs.symm.trans gt,Or.inl (congrArg Prod.fst fs.symm)⟩
      · have fs := fi ((fr z).trans h)
        have gt := gi ((gr z).trans (h.trans eq))
        exact ⟨fs.symm.trans gt,Or.inr (congrArg Prod.fst fs.symm)⟩
    · rintro ⟨rfl,h⟩
      obtain ⟨i,j⟩ := s
      change i = 0 ∨ i = 1 at h
      rcases h with rfl|rfl
      · rw [fl,gl]
      · rw [fr,gr]
  obtain ⟨e,he⟩ := annulus_from_rectangles F G fi gi seam
  rw [← rf,← rg]
  refine ⟨e,?_,?_⟩
  · rw [he,joinedLevel,← eqC,funext fa,funext gb]
  · rw [he,joinedLevel,← eqD,funext fc,funext gd]


/-- The whole closed region between the two circles is an annulus with
these exact boundary components. -/
theorem OuterSides.annulus_of_circles {q : Y} (h : OuterSides P C D p q)
    (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (ec : Disjoint C P) (ed : Disjoint D P) (apart : Disjoint C D) :
    ∃ e : Circle × I ≃ₜ ↥(betweenRegion C D p q),
      C = annulusLevel e 0 ∧ D = annulusLevel e 1 := by
  obtain ⟨x,y,u,v,l,r,a,b,c,d,U,V,il,ir,ia,ib,ic,id',dis,lc,rc,ld,rd,
    ab,cd,op,co,hc,op',co',hd,bd,bd',meet,all⟩ := h.cells_of_circles hc hd ec ed apart
  rw [← all]
  exact annulus_of_cells il ir ia ib ic id' dis lc rc ld rd ab cd
    op co hc op' co' hd bd bd' meet apart

theorem OuterSides.annulus {q : Y} (h : OuterSides P C D p q)
    (ec : EssentialCurve P C) (ed : EssentialCurve P D) (apart : Disjoint C D) :
    ∃ e : Circle × I ≃ₜ ↥(betweenRegion C D p q),
      C = annulusLevel e 0 ∧ D = annulusLevel e 1 :=
  h.annulus_of_circles ec.1 ed.1 ec.2.1 ed.2.1 apart

/-- Two disjoint freely homotopic essential circles on a finite-marked
sphere bound an embedded closed annulus avoiding the marked set. -/
theorem _root_.Surface.Curves.Free.bounds_annulus {g : ℝ → Y} (h : Free P f g) (hf : Simple f)
    (hg : Simple g) (fin : P.Finite) (ef : EssentialCurve P (range f))
    (dis : Disjoint (range f) (range g)) :
    ∃ (A : Set Y) (e : Circle × I ≃ₜ ↥A), Disjoint A P ∧
      range f = annulusLevel e 0 ∧ range g = annulusLevel e 1 := by
  obtain ⟨p,q,o⟩ := h.outer_sides hf hg fin ef dis
  have eg := h.essential ⟨Homeomorph.refl _⟩ fin hf hg ef
  obtain ⟨e,l,r⟩ := o.annulus ef eg dis
  exact ⟨_,e,(o.region hf.circle hg.circle).2.1,l,r⟩

/-- A purely topological proof of the disjoint case, using the annulus
and two outside collars. -/
theorem _root_.Surface.Curves.Free.disjoint_isotopy_via_annulus {g : ℝ → Y} (h : Free P f g) (hf : Simple f)
    (hg : Simple g) (fin : P.Finite) (ef : EssentialCurve P (range f))
    (dis : Disjoint (range f) (range g)) : CurveIsotopic P (range f) (range g) := by
  obtain ⟨_,e,_,l,r⟩ := h.bounds_annulus hf hg fin ef dis
  exact h.isotopic_of_bounding_annulus hf hg fin ef (fun c => round_sphere_circle c) e l r

end Surface.Annulus
end
