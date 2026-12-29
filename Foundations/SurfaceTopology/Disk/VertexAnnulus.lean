/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.VertexNeighborhoods
public import Foundations.SurfaceTopology.Disk.DiskIsotopy
public import Foundations.SurfaceTopology.Annulus.SphereAnnulus

@[expose] public section
open Set Function Metric Topology Surface Thurston Thurston.Sphere
open Surface.Annulus Surface.Separation Surface.Curves
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Disk
open Pants

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- The boundary of a parametrized cell is itself a Jordan circle. -/
theorem IsotopyCell.boundary_jordan (D : IsotopyCell S) :
    Nonempty (↥(frontier D.A) ≃ₜ Circle) := by
  let f : Circle → S := fun z => (D.e ⟨z.val,sphere_subset_closedBall z.property⟩).val
  have cf : Continuous f := continuous_subtypeVal.comp (D.e.continuous.comp
    (continuous_subtypeVal.subtype_mk _))
  have fi : Injective f := fun x y h => Subtype.ext (congrArg (fun z : UnitDisk => z.val)
    (D.e.injective (Subtype.ext h)))
  have fr : range f = frontier D.A := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact (D.boundary _).mpr (Circle.norm_coe x)
    · intro hz
      let w := D.e.symm ⟨z,D.closed.closure_subset hz.1⟩
      have hw : (D.e w).val = z := congrArg Subtype.val (D.e.apply_symm_apply _)
      have n : ‖w.val‖ = 1 := (D.boundary w).mp (by rwa [hw])
      exact ⟨⟨w.val,mem_sphere_zero_iff_norm.mpr n⟩,hw⟩
  exact ⟨(Homeomorph.setCongr fr.symm).trans (cf.isClosedEmbedding fi).isEmbedding.toHomeomorph.symm⟩

/-- The Jordan side of a cell containing an interior point is exactly
the ambient interior (the connected interior is relatively clopen
in the complement of the frontier). -/
theorem sphere_cell_inside_side (D : IsotopyCell Y) {p : Y} (hp : p ∈ interior D.A) :
    side (frontier D.A) p = interior D.A := by
  have sub : interior D.A ⊆ (frontier D.A)ᶜ := fun _ i b => b.2 i
  have cov : side (frontier D.A) p ⊆ interior D.A ∪ D.Aᶜ := by
    intro z hz
    by_cases h : z ∈ D.A
    · exact Or.inl (by by_contra n; exact side_sub _ _ hz ⟨subset_closure h,n⟩)
    · exact Or.inr h
  exact Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      D.closed.isOpen_compl (disjoint_left.mpr (fun _ h m => m (interior_subset h)))
      cov ⟨p,mem_connectedComponentIn (sub hp),hp⟩)
    (D.interior_connected.isPreconnected.subset_connectedComponentIn hp sub)

theorem sphere_cell_outside_side (D : IsotopyCell Y) {r : Y} (hr : r ∉ D.A) :
    side (frontier D.A) r = D.Aᶜ := by
  obtain ⟨p,hp⟩ := D.interior_connected.nonempty
  have h := sphere_cell_inside_side D hp
  have rp : r ∉ side (frontier D.A) p := by rw [h]; exact fun m => hr (interior_subset m)
  have pc : p ∈ (frontier D.A)ᶜ := fun hz => hz.2 hp
  have rc : r ∈ (frontier D.A)ᶜ := fun hz => hr (D.closed.closure_subset hz.1)
  ext z
  constructor
  · intro hz ha
    have hi : z ∈ interior D.A := by
      by_contra n
      exact side_sub _ _ hz ⟨subset_closure ha,n⟩
    have ez := same hz (h.symm ▸ hi)
    exact rp (ez ▸ mem_connectedComponentIn rc)
  · intro hz
    have zc : z ∈ (frontier D.A)ᶜ := fun b => hz (D.closed.closure_subset b.1)
    exact two_of_circle D.boundary_jordan pc rc zc rp (by rw [h]; exact fun m => hz (interior_subset m))

/-- Exact annulus complement between nested cells on the sphere,
not merely some annulus with their boundary circles. -/
theorem sphere_nested_cell_annulus (O B : IsotopyCell Y)
    (sub : B.A ⊆ interior O.A) {r : Y} (hr : r ∉ O.A) :
    ∃ e : Circle × I ≃ₜ ↥(O.A \ interior B.A),
      frontier B.A = annulusLevel e 0 ∧ frontier O.A = annulusLevel e 1 := by
  obtain ⟨p,hp⟩ := B.interior_connected.nonempty
  have sp := sphere_cell_inside_side B hp
  have sr := sphere_cell_outside_side O hr
  have bp : p ∈ (frontier B.A)ᶜ := fun b => b.2 hp
  have or : r ∈ (frontier O.A)ᶜ := fun b => hr (O.closed.closure_subset b.1)
  have br : r ∈ (frontier B.A)ᶜ := fun b => hr (interior_subset (sub (B.closed.closure_subset b.1)))
  have op : p ∈ (frontier O.A)ᶜ := fun b => b.2 (sub (interior_subset hp))
  have dis : Disjoint (frontier B.A) (frontier O.A) :=
    disjoint_left.mpr fun _ a b => b.2 (sub (B.closed.closure_subset a.1))
  have sides : OuterSides {p,r} (frontier B.A) (frontier O.A) p r := by
    refine ⟨by simp,by simp,?_,?_,?_,?_⟩
    · rw [sp,sr]
      exact disjoint_left.mpr fun _ a b => b (interior_subset (sub (interior_subset a)))
    · rw [sp]
      exact disjoint_left.mpr fun _ a b => b.2 (sub (interior_subset a))
    · rw [sr]
      exact disjoint_left.mpr fun _ a b => a (interior_subset (sub (B.closed.closure_subset b.1)))
    · rintro z (rfl|h)
      · exact Or.inl (sp.symm ▸ hp)
      · exact Or.inr ((mem_singleton_iff.mp h).symm ▸ mem_connectedComponentIn or)
  obtain ⟨e,e0,e1⟩ := sides.annulus_of_circles B.boundary_jordan O.boundary_jordan
    (disjoint_right.mpr (by rintro z (rfl|h); exact bp; exact (mem_singleton_iff.mp h).symm ▸ br))
    (disjoint_right.mpr (by rintro z (rfl|h); exact op; exact (mem_singleton_iff.mp h).symm ▸ or)) dis
  have eq : betweenRegion (frontier B.A) (frontier O.A) p r = O.A \ interior B.A := by
    rw [betweenRegion,sp,sr]
    ext z
    simp only [mem_compl_iff,mem_union,mem_sdiff,not_or,not_not]
    exact and_comm
  let f := e.trans (Homeomorph.setCongr eq)
  exact ⟨f,e0,e1⟩

omit [T2Space S] in
/-- For a set lying inside a closed ambient region, relative and
ambient interiors agree. -/
theorem subtype_preimage_interior_of_subset_interior {A B : Set S}
    (sub : B ⊆ interior A) :
    (Subtype.val : A → S) ⁻¹' interior B = interior ((Subtype.val : A → S) ⁻¹' B) := by
  ext x
  constructor
  · intro h
    exact mem_interior.mpr ⟨Subtype.val ⁻¹' interior B,preimage_mono interior_subset,
      isOpen_interior.preimage continuous_subtypeVal,h⟩
  · intro h
    obtain ⟨U,us,uo,xu⟩ := mem_interior.mp h
    obtain ⟨W,wo,ew⟩ := isOpen_induced_iff.mp uo
    have xB : x.val ∈ B := us xu
    refine mem_interior.mpr ⟨W ∩ interior A,?_,wo.inter isOpen_interior,?_,sub xB⟩
    · intro z hz
      let w : A := ⟨z,interior_subset hz.2⟩
      exact us (ew ▸ (show w ∈ Subtype.val ⁻¹' W from hz.1))
    · exact (show x ∈ Subtype.val ⁻¹' W from ew.symm ▸ xu)

/-- The entire complement of the inner open disk inside an outer
closed disk is an annulus on any Hausdorff ambient space. Reduce to
the sphere using the outer disk homeomorphism and preserve the
ambient interiors, not just the boundaries. -/
theorem nested_cell_annulus (O B : IsotopyCell S) (sub : B.A ⊆ interior O.A) :
    ∃ e : Circle × I ≃ₜ ↥(O.A \ interior B.A),
      frontier B.A = annulusLevel e 0 ∧ frontier O.A = annulusLevel e 1 := by
  obtain ⟨D,cv,ov,bd⟩ := sphere_two_cells
  let A := D false
  obtain ⟨r,hr⟩ := (D true).interior_connected.nonempty
  have rout : r ∉ A.A := fun h => (ov false true (by decide) ⟨h,interior_subset hr⟩).2.2 hr
  let e : O.A ≃ₜ A.A := O.e.symm.trans A.e
  let F : UnitDisk → Y := fun z => (e ⟨(B.e z).val,interior_subset (sub (B.e z).property)⟩).val
  have cf : Continuous F := continuous_subtypeVal.comp (e.continuous.comp
    ((continuous_subtypeVal.comp B.e.continuous).subtype_mk _))
  have fi : Injective F := fun x y h => B.e.injective (Subtype.ext
    (congrArg (fun z : O.A => z.val) (e.injective (Subtype.ext h))))
  let K := range F
  have es (x : O.A) : x.val ∈ interior O.A ↔ (e x).val ∈ interior A.A := by
    let z := O.e.symm x
    have hz : O.e z = x := O.e.apply_symm_apply x
    rw [← hz,O.interior_iff]
    change ‖z.val‖ < 1 ↔ (A.e (O.e.symm (O.e z))).val ∈ interior A.A
    rw [O.e.symm_apply_apply,A.interior_iff]
  have ks : K ⊆ interior A.A := by
    rintro _ ⟨z,rfl⟩
    exact (es _).mp (sub (B.e z).property)
  have bm (x : O.A) : x.val ∈ B.A ↔ (e x).val ∈ K := by
    constructor
    · intro hx
      obtain ⟨z,hz⟩ := B.e.surjective ⟨x.val,hx⟩
      refine ⟨z,congrArg (fun w : O.A => (e w).val) (Subtype.ext (congrArg (fun w : B.A => w.val) hz))⟩
    · rintro ⟨z,hz⟩
      have eq := e.injective (Subtype.ext hz)
      exact (congrArg Subtype.val eq) ▸ (B.e z).property
  have beq : (Subtype.val : O.A → S) ⁻¹' B.A =
      e ⁻¹' ((Subtype.val : A.A → Y) ⁻¹' K) := ext bm
  have im (x : O.A) : x.val ∈ interior B.A ↔ (e x).val ∈ interior K := by
    change x ∈ Subtype.val ⁻¹' interior B.A ↔
      x ∈ e ⁻¹' ((Subtype.val : A.A → Y) ⁻¹' interior K)
    rw [subtype_preimage_interior_of_subset_interior sub,
      subtype_preimage_interior_of_subset_interior ks,beq,e.preimage_interior]
  have kc : IsClosed K := (isCompact_range cf).isClosed
  have bdmap (x : O.A) : x.val ∈ frontier B.A ↔ (e x).val ∈ frontier K := by
    rw [B.closed.frontier_eq,kc.frontier_eq]
    exact and_congr (bm x) (not_congr (im x))
  let C : IsotopyCell Y := {
    A := K
    e := (cf.isClosedEmbedding fi).isEmbedding.toHomeomorph
    boundary := fun z => (bdmap ⟨(B.e z).val,interior_subset (sub (B.e z).property)⟩).symm.trans (B.boundary z) }
  obtain ⟨a,a0,a1⟩ := sphere_nested_cell_annulus A C ks rout
  let w (z : Circle × I) : O.A := e.symm ⟨(a z).val,(a z).property.1⟩
  have cw : Continuous w := e.symm.continuous.comp ((continuous_subtypeVal.comp a.continuous).subtype_mk _)
  have iw : Injective (Subtype.val ∘ w) := fun x y h =>
    a.injective (Subtype.ext (congrArg (fun z : A.A => z.val) (e.symm.injective (Subtype.ext h))))
  have we (z : Circle × I) : (e (w z)).val = (a z).val :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have rg : range (Subtype.val ∘ w) = O.A \ interior B.A := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      refine ⟨(w z).property,fun h => (a z).property.2 (by rw [← we]; exact (im _).mp h)⟩
    · rintro ⟨hx,hi⟩
      let xO : O.A := ⟨x,hx⟩
      have inc : (e xO).val ∈ A.A \ interior K :=
        ⟨(e xO).property,fun h => hi ((im xO).mpr h)⟩
      obtain ⟨z,hz⟩ := a.surjective ⟨(e xO).val,inc⟩
      refine ⟨z,?_⟩
      change (w z).val = x
      exact congrArg Subtype.val (e.injective (Subtype.ext ((we z).trans (congrArg Subtype.val hz))))
  let f := ((continuous_subtypeVal.comp cw).isClosedEmbedding iw).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr rg)
  have val (z : Circle × I) : (f z).val = (w z).val := rfl
  have outer_bd (x : O.A) : x.val ∈ frontier O.A ↔ (e x).val ∈ frontier A.A := by
    rw [O.closed.frontier_eq,A.closed.frontier_eq]
    exact and_congr (iff_of_true x.property (e x).property) (not_congr (es x))
  have level (J : Set S) (L : Set Y) (incl : J ⊆ O.A)
      (iffL : ∀ x : O.A, x.val ∈ J ↔ (e x).val ∈ L) (t : I)
      (lev : L = annulusLevel a t) : J = annulusLevel f t := by
    ext x
    constructor
    · intro h
      let xO : O.A := ⟨x,incl h⟩
      have m : (e xO).val ∈ annulusLevel a t := lev ▸ (iffL xO).mp h
      obtain ⟨z,hz⟩ := m
      exact ⟨z,(val (z,t)).trans (congrArg Subtype.val
        (e.injective (Subtype.ext ((we (z,t)).trans hz))))⟩
    · rintro ⟨z,rfl⟩
      change (f (z,t)).val ∈ J
      rw [val]
      apply (iffL (w (z,t))).mpr
      rw [we,lev]
      exact mem_range_self z
  exact ⟨f,level (frontier B.A) (frontier C.A) (fun _ h => interior_subset (sub (B.closed.closure_subset h.1))) bdmap 0 a0,
    level (frontier O.A) (frontier A.A) (fun _ h => O.closed.closure_subset h.1) outer_bd 1 a1⟩

/-- A continuous interpolation through circle homeomorphisms induces
a level-preserving annulus homeomorphism. -/
def annulusInterpolation (F : C(I × Circle,Circle))
    (bij : ∀ t, Bijective (fun z => F (t,z))) : Circle × I ≃ₜ Circle × I := by
  let g (z : Circle × I) := (F (z.2,z.1),z.2)
  have cg : Continuous g := (F.continuous.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
  have bg : Bijective g := by
    constructor
    · rintro ⟨x,t⟩ ⟨y,s⟩ h
      have eq := Prod.mk.inj h
      obtain ⟨hxy,hts⟩ := eq
      change t = s at hts
      subst s
      exact Prod.ext ((bij t).1 hxy) rfl
    · rintro ⟨y,t⟩
      obtain ⟨x,hx⟩ := (bij t).2 y
      exact ⟨(x,t),Prod.ext hx rfl⟩
  exact (show Continuous (Equiv.ofBijective g bg) from cg).homeoOfEquivCompactToT2

theorem annulusInterpolation_apply (F : C(I × Circle,Circle))
    (bij : ∀ t, Bijective (fun z => F (t,z))) (z : Circle × I) :
    annulusInterpolation F bij z = (F (z.2,z.1),z.2) := rfl

/-- Glue a prescribed inner-disk homeomorphism to an annulus
interpolation which matches it on the inner circle and the identity
on the outer circle. Requires only the interpolating boundary
homeomorphisms, not a separate disk-extension hypothesis. -/
theorem vertex_extension_of_annular_interpolation (O B C : IsotopyCell S)
    (bs : B.A ⊆ interior O.A) (cs : C.A ⊆ interior O.A)
    (w : B.A ≃ₜ C.A)
    (e : Circle × I ≃ₜ ↥(O.A \ interior B.A))
    (f : Circle × I ≃ₜ ↥(O.A \ interior C.A))
    (e0 : frontier B.A = annulusLevel e 0) (e1 : frontier O.A = annulusLevel e 1)
    (f0 : frontier C.A = annulusLevel f 0)
    (F : C(I × Circle,Circle)) (bij : ∀ t, Bijective (fun z => F (t,z)))
    (inner : ∀ z : Circle, (w ⟨(e (z,0)).val,B.closed.closure_subset
      ((e0.symm ▸ mem_range_self z : (e (z,0)).val ∈ frontier B.A)).1⟩).val =
        (f (F (0,z),0)).val)
    (outer : ∀ z : Circle, (f (F (1,z),1)).val = (e (z,1)).val) :
    ∃ g : O.A ≃ₜ O.A,
      (∀ x : B.A, (g ⟨x.val,interior_subset (bs x.property)⟩).val = (w x).val) ∧
      ∀ x : O.A, x.val ∈ frontier O.A → g x = x := by
  let U := O.A \ interior B.A
  let V := O.A \ interior C.A
  let H := annulusInterpolation F bij
  let v : U ≃ₜ V := e.symm.trans (H.trans f)
  have ev (z : Circle) (t : I) : (v (e (z,t))).val = (f (F (t,z),t)).val := by
    change (f (H (e.symm (e (z,t))))).val = _
    rw [e.symm_apply_apply,annulusInterpolation_apply]
  have u0 (z : Circle) : (e (z,0)).val ∈ frontier B.A := e0.symm ▸ mem_range_self z
  have seam (x : B.A) (y : U) : (w x).val = (v y).val ↔ x.val = y.val := by
    constructor
    · intro h
      have m : (w x).val ∈ frontier C.A := by
        rw [C.closed.frontier_eq]
        exact ⟨(w x).property,fun k => (v y).property.2 (h ▸ k)⟩
      have z0 : (v y).val ∈ annulusLevel f 0 := h ▸ (f0 ▸ m)
      obtain ⟨z,hz⟩ := z0
      obtain ⟨⟨a,t⟩,rfl⟩ := e.surjective y
      rw [ev] at hz
      have te : t = 0 := (congrArg Prod.snd (f.injective (Subtype.ext hz))).symm
      subst t
      have we := inner a
      exact congrArg Subtype.val (w.injective (Subtype.ext (h.trans ((ev a 0).trans we.symm))))
    · intro h
      have m : y.val ∈ frontier B.A := by
        rw [B.closed.frontier_eq]
        exact ⟨h ▸ x.property,y.property.2⟩
      obtain ⟨z,hz⟩ := (e0 ▸ m : y.val ∈ annulusLevel e 0)
      have ey : e (z,0) = y := Subtype.ext hz
      rw [← ey,ev]
      exact congrArg Subtype.val (congrArg w (Subtype.ext (h.trans hz.symm))) |>.trans (inner z)
  have cu : IsCompact U := isCompact_iff_compactSpace.mpr e.compactSpace
  obtain ⟨g,gb,gu⟩ := glue_compact_homeos
    (isCompact_iff_compactSpace.mpr B.e.compactSpace) cu w v seam
  have unionB : B.A ∪ U = O.A := by
    ext x
    constructor
    · rintro (h|h)
      · exact interior_subset (bs h)
      · exact h.1
    · intro h
      by_cases bm : x ∈ B.A
      · exact Or.inl bm
      · exact Or.inr ⟨h,fun i => bm (interior_subset i)⟩
  have unionC : C.A ∪ V = O.A := by
    ext x
    constructor
    · rintro (h|h)
      · exact interior_subset (cs h)
      · exact h.1
    · intro h
      by_cases cm : x ∈ C.A
      · exact Or.inl cm
      · exact Or.inr ⟨h,fun i => cm (interior_subset i)⟩
  let G := (Homeomorph.setCongr unionB.symm).trans (g.trans (Homeomorph.setCongr unionC))
  refine ⟨G,gb,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := (e1 ▸ hx : x.val ∈ annulusLevel e 1)
  apply Subtype.ext
  change (g ⟨x.val,_⟩).val = x.val
  have key := gu (e (z,1))
  rw [ev,outer] at key
  have eg : (⟨(e (z,1)).val,Or.inr (e (z,1)).property⟩ : ↥(B.A ∪ U)) =
      ⟨x.val,unionB.symm ▸ x.property⟩ := Subtype.ext hz
  rw [eg] at key
  exact key.trans hz

/-- Transport a cell by an ambient homeomorphism. -/
def IsotopyCell.imageHomeomorph (B : IsotopyCell S) (h : S ≃ₜ S) : IsotopyCell S where
  A := h '' B.A
  e := B.e.trans (h.image B.A)
  boundary := fun z => by
    change h (B.e z).val ∈ frontier (h '' B.A) ↔ _
    rw [← h.image_frontier,h.injective.mem_set_image]
    exact B.boundary z

/-- The annulus extension is exactly the inverse-embedding extension
needed in the vertex correction. The remaining input is an
interpolation of the two boundary circle correspondences. -/
theorem vertex_inverse_extension_of_interpolation (O B : IsotopyCell S)
    (h : S ≃ₜ S) (bs : B.A ⊆ interior O.A)
    (inc : MapsTo h B.A (interior O.A))
    (interpolate : ∀ (e : Circle × I ≃ₜ ↥(O.A \ interior (h '' B.A)))
      (f : Circle × I ≃ₜ ↥(O.A \ interior B.A)),
      frontier (h '' B.A) = annulusLevel e 0 → frontier O.A = annulusLevel e 1 →
      frontier B.A = annulusLevel f 0 → frontier O.A = annulusLevel f 1 →
      ∃ F : C(I × Circle,Circle), (∀ t, Bijective (fun z => F (t,z))) ∧
        (∀ z : Circle, h.symm (e (z,0)).val = (f (F (0,z),0)).val) ∧
        ∀ z : Circle, (f (F (1,z),1)).val = (e (z,1)).val) :
    ∃ f : UnitDisk ≃ₜ UnitDisk,
      (∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z) ∧
      ∀ x (hx : x ∈ B.A),
        (O.e (f (O.e.symm ⟨h x,interior_subset (inc hx)⟩))).val = x := by
  let C := B.imageHomeomorph h
  have cs : C.A ⊆ interior O.A := mapsTo_iff_image_subset.mp inc
  obtain ⟨e,e0,e1⟩ := nested_cell_annulus O C cs
  obtain ⟨f,f0,f1⟩ := nested_cell_annulus O B bs
  obtain ⟨F,bij,inner,outer⟩ := interpolate e f e0 e1 f0 f1
  let w : C.A ≃ₜ B.A := (h.image B.A).symm
  have bd (x : C.A) : x.val ∈ frontier C.A ↔ (w x).val ∈ frontier B.A := by
    change x.val ∈ frontier (h '' B.A) ↔ h.symm x.val ∈ frontier B.A
    rw [← h.image_frontier,h.image_eq_preimage_symm]
    rfl
  obtain ⟨g,key,fix⟩ := vertex_extension_of_annular_interpolation O C B cs bs w
    e f e0 e1 f0 F bij inner outer
  let G := O.e.trans (g.trans O.e.symm)
  refine ⟨G,?_,?_⟩
  · intro z hz
    apply O.e.injective
    change O.e (O.e.symm (g (O.e z))) = O.e z
    rw [O.e.apply_symm_apply,fix _ ((O.boundary z).mpr hz)]
  · intro x hx
    change (O.e (O.e.symm (g (O.e (O.e.symm ⟨h x,interior_subset (inc hx)⟩))))).val = x
    rw [O.e.apply_symm_apply,O.e.apply_symm_apply]
    exact (key ⟨h x,mem_image_of_mem h hx⟩).trans (h.symm_apply_apply x)

end Surface.Disk
end
