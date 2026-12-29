/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.SphereAnnulus
public import Foundations.SurfaceTopology.Bigon.SurfaceBigonLift
@[expose] public section
open Surface.Annulus
open Set Function Topology Filter Surface Thurston Thurston.Sphere
open scoped unitInterval
noncomputable section
namespace Surface.Curves
open Pants

/-- A compact connected parametrization has no multiple sheets if it is
locally injective, open at every multiple point and has a singleton fiber. -/
theorem compact_single_sheet {X S : Type} [TopologicalSpace X] [CompactSpace X]
    [PreconnectedSpace X] [T2Space X] [TopologicalSpace S] [T2Space S]
    {f : X → S} (cf : Continuous f)
    (loc : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U)
    (op : ∀ x y, f x = f y → x ≠ y → ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x))
    (a : X) (single : ∀ y, f a = f y → a = y) : Injective f := by
  let R : Set (X × X) := {z | f z.1 = f z.2 ∧ z.1 ≠ z.2}
  have closed : IsClosed R := by
    apply isClosed_of_closure_subset
    rintro ⟨x,y⟩ h
    refine ⟨closure_minimal (show R ⊆ {z | f z.1 = f z.2} from fun _ hz => hz.1)
      (isClosed_eq (cf.comp continuous_fst) (cf.comp continuous_snd)) h,?_⟩
    change x ≠ y
    rintro rfl
    obtain ⟨U,o,xu,i⟩ := loc x
    obtain ⟨z,⟨l,r⟩,e,n⟩ := mem_closure_iff.mp h _ (o.prod o) ⟨xu,xu⟩
    exact n (i l r e)
  have cl : IsClosed (Prod.fst '' R) := isClosedMap_fst_of_compactSpace R closed
  have oo : IsOpen (Prod.fst '' R) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨⟨x,y⟩,⟨e,n⟩,rfl⟩
    change f x = f y at e
    change x ≠ y at n
    obtain ⟨U,V,ou,ov,xu,yv,d⟩ := t2_separation n
    have nh := op y x e.symm n.symm V (ov.mem_nhds yv)
    rw [← e] at nh
    filter_upwards [ou.mem_nhds xu,cf.continuousAt.preimage_mem_nhds nh] with z hz h
    obtain ⟨w,hw,ew⟩ := h
    exact ⟨(z,w),⟨ew.symm,fun eq => disjoint_left.mp d hz (by change z = w at eq; rwa [eq])⟩,rfl⟩
  have empty := (isClopen_iff.mp (show IsClopen (Prod.fst '' R) from ⟨cl,oo⟩)).resolve_right (by
    intro eq
    obtain ⟨⟨x,y⟩,⟨e,n⟩,h⟩ := eq.symm.subset (mem_univ a)
    change x = a at h
    subst x
    exact n (single y e))
  intro x y e
  by_contra n
  exact (show x ∈ Prod.fst '' R from ⟨(x,y),⟨e,n⟩,rfl⟩) |> empty.subset

/-- Construct an annulus on a surface from separated circles on a
compactified cyclic cover. Local charts are needed only away from the
ends. The projection is proved injective on the whole closed band. -/
theorem _root_.Surface.Annulus.OuterSides.project_annulus {S : Type} [TopologicalSpace S] [T2Space S]
    {P C D : Set Y} {p q : Y} (h : OuterSides P C D p q)
    (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (ec : Disjoint C P) (ed : Disjoint D P) (apart : Disjoint C D)
    (π : Y → S)
    (charts : ∀ x ∉ P, ∃ e : OpenPartialHomeomorph Y S, x ∈ e.source ∧
      ∀ z ∈ e.source, π z = e z)
    (edge : ∀ x ∈ C ∪ D, ∀ y ∈ betweenRegion C D p q, π x = π y → x = y) :
    ∃ (A : Set S) (e : Circle × I ≃ₜ A),
      π '' C = annulusLevel e 0 ∧ π '' D = annulusLevel e 1 := by
  obtain ⟨e,l,r⟩ := h.annulus_of_circles hc hd ec ed apart
  obtain ⟨_,clear,sub,bd⟩ := h.region hc hd
  let B := betweenRegion C D p q
  let F : B → S := fun x => π x.val
  let : CompactSpace B := e.compactSpace
  let : PreconnectedSpace B := by
    constructor
    simpa only [e.surjective.range_eq] using isPreconnected_range e.continuous
  have chart (x : B) := charts x.val (disjoint_left.mp clear x.property)
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨a,xa,eq⟩ := chart x
    apply ((a.continuousAt xa).comp (continuous_subtypeVal.continuousAt (x:=x))).congr
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds (a.open_source.mem_nhds xa)] with y hy
    exact (eq y hy).symm
  have loc (x : B) : ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn F U := by
    obtain ⟨a,xa,eq⟩ := chart x
    refine ⟨Subtype.val ⁻¹' a.source,a.open_source.preimage continuous_subtypeVal,xa,?_⟩
    intro y hy z hz eq'
    exact Subtype.ext (a.injOn hy hz ((eq y hy).symm.trans (eq'.trans (eq z hz))))
  have op (x y : B) (same : F x = F y) (ne : x ≠ y) (U : Set B) (hu : U ∈ 𝓝 x) :
      F '' U ∈ 𝓝 (F x) := by
    have xi : x.val ∈ interior B := by
      by_contra no
      exact ne (Subtype.ext (edge _ (bd ⟨subset_closure x.property,no⟩) _ y.property same))
    obtain ⟨a,xa,eq⟩ := chart x
    obtain ⟨W,wu,wo,xw⟩ := mem_nhds_iff.mp hu
    obtain ⟨V,vo,ve⟩ := isOpen_induced_iff.mp wo
    have xv : x.val ∈ V := (show x ∈ Subtype.val ⁻¹' V by rwa [ve])
    let N := (V ∩ interior B) ∩ a.source
    have no : IsOpen N := (vo.inter isOpen_interior).inter a.open_source
    have oo := a.isOpen_image_of_subset_source no inter_subset_right
    apply mem_of_superset (oo.mem_nhds (show F x ∈ a '' N from ⟨_,⟨⟨xv,xi⟩,xa⟩,(eq _ xa).symm⟩))
    rintro _ ⟨z,⟨⟨zv,zi⟩,za⟩,rfl⟩
    exact ⟨⟨z,interior_subset zi⟩,wu (by rw [← ve]; exact zv),eq z za⟩
  let a := e (1,0)
  have ac : a.val ∈ C := l.symm.subset ⟨1,rfl⟩
  have inj := compact_single_sheet cf loc op a (fun y eq => Subtype.ext
    (edge _ (Or.inl ac) _ y.property eq))
  let E := e.trans (cf.isClosedEmbedding inj).isEmbedding.toHomeomorph
  have level (t : I) : π '' annulusLevel e t = annulusLevel E t := by
    unfold annulusLevel
    rw [← range_comp]
    rfl
  exact ⟨range F,E,l.symm ▸ level 0,r.symm ▸ level 1⟩

/-- Other lifted components that escape towards an end cannot enter
the compact band without crossing one of the chosen boundary circles. -/
theorem _root_.Surface.Annulus.OuterSides.project_annulus_of_escaping_lifts {S : Type} [TopologicalSpace S] [T2Space S]
    {P C D : Set Y} {p q : Y} (h : OuterSides P C D p q)
    (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (ec : Disjoint C P) (ed : Disjoint D P) (apart : Disjoint C D)
    (π : Y → S)
    (charts : ∀ x ∉ P, ∃ e : OpenPartialHomeomorph Y S, x ∈ e.source ∧
      ∀ z ∈ e.source, π z = e z)
    (inj : InjOn π (C ∪ D))
    (escape : ∀ y ∉ P, y ∉ C ∪ D → π y ∈ π '' (C ∪ D) →
      ∃ L : Set Y, y ∈ L ∧ IsPreconnected L ∧ Disjoint L (C ∪ D) ∧
        (closure L ∩ P).Nonempty) :
    ∃ (A : Set S) (e : Circle × I ≃ₜ A),
      π '' C = annulusLevel e 0 ∧ π '' D = annulusLevel e 1 := by
  apply h.project_annulus hc hd ec ed apart π charts
  intro x hx y hy eq
  by_cases m : y ∈ C ∪ D
  · exact inj hx m eq
  obtain ⟨cl,clear,_,bd⟩ := h.region hc hd
  obtain ⟨L,yl,conn,off,z,zl,zp⟩ := escape y (disjoint_left.mp clear hy) m ⟨x,hx,eq⟩
  let B := betweenRegion C D p q
  have split : L ⊆ interior B ∪ Bᶜ := by
    intro w hw
    by_cases wb : w ∈ B
    · exact Or.inl (by by_contra no; exact disjoint_left.mp off hw (bd ⟨subset_closure wb,no⟩))
    · exact Or.inr wb
  have yi : y ∈ interior B := by by_contra no; exact m (bd ⟨subset_closure hy,no⟩)
  have sub := conn.subset_left_of_subset_union isOpen_interior cl.isOpen_compl
    (disjoint_left.mpr (fun _ a b => b (interior_subset a))) split ⟨y,yl,yi⟩
  exact (disjoint_left.mp clear (closure_minimal (sub.trans interior_subset) cl zl) zp).elim

end Surface.Curves
end
#print axioms Surface.Annulus.OuterSides.project_annulus_of_escaping_lifts
