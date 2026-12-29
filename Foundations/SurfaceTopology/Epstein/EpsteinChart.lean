/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinSleeve
@[expose] public section
open Surface.Annulus Surface.Disk
open Set Function Topology Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]
open Thurston.Sphere Pants

theorem inverse_on_unique {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Z] [Nonempty X] (k : C(X,Z)) (U : Set X)
    (uniq : ∀ a ∈ U, ∀ b, k a = k b → a = b) :
    ContinuousOn (invFun k) (k '' U) ∧ LeftInvOn (invFun k) k U := by
  have l : LeftInvOn (invFun k) k U :=
    fun a h => (uniq a h _ (invFun_eq (mem_range_self a)).symm).symm
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr ?_,l⟩
  apply continuous_iff_isClosed.mpr
  intro K cl
  have eq : ((k '' U).domRestrict (invFun k)) ⁻¹' K =
      (Subtype.val : ↥(k '' U) → Z) ⁻¹' (k '' K) := by
    ext z
    obtain ⟨a,ha,e⟩ := z.property
    change invFun k z.val ∈ K ↔ z.val ∈ k '' K
    rw [← e,l ha]
    exact ⟨fun h => ⟨a,h,rfl⟩,by rintro ⟨b,hb,h⟩; rwa [uniq a ha b h.symm]⟩
  rw [eq]; exact (k.continuous.isClosedMap K cl).preimage continuous_subtypeVal

namespace Cut
variable [ChartedSpace Plane S] (D : Cut S)

theorem exterior_band {G : Set S} (cl : IsClosed G) (off : Disjoint (range D.b) G) (i : Bool) :
    ∃ E : Cut S, E.level 0 = D.level (if i then 1 else 0) ∧ Disjoint (range E.b) G ∧
      range E.b ∩ range D.b ⊆ E.level 0 ∧ E.level 0 ⊆ interior (range D.b ∪ range E.b) := by
  let e := (D.b.continuous.isClosedEmbedding D.inj).isEmbedding.toHomeomorph
  let a := if i then ((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph).trans e else e
  have level : annulusLevel a 0 = D.level (if i then 1 else 0) := by
    cases i
    · rfl
    · change D.level (σ (0:I)) = D.level 1
      rw [unitInterval.symm_zero]
  obtain ⟨b,ib,dis,zero,away⟩ := surface_outside_collar_of_bicollar a cl off
    (annulus_end_bicollar a 0)
  let E : Cut S := ⟨b,ib⟩
  have eq : E.level 0 = annulusLevel a 0 := congrArg range (funext zero)
  have meet : range E.b ∩ range D.b ⊆ E.level 0 := by
    rintro _ ⟨⟨⟨z,t⟩,rfl⟩,m⟩
    have t0 : t = 0 := by by_contra h; exact away z t h m
    subst t; exact ⟨z,rfl⟩
  refine ⟨E,eq.trans level,dis,meet,?_⟩
  let r := ((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph).trans a
  let R : Cut S := ⟨⟨Subtype.val ∘ r,continuous_subtypeVal.comp r.continuous⟩,
    Subtype.val_injective.comp r.injective⟩
  have last : R.level 1 = E.level 0 := by
    change annulusLevel a (σ (1:I)) = _
    rw [unitInterval.symm_one,eq]
  have sub : range R.b ⊆ range D.b := by rintro _ ⟨x,rfl⟩; exact (r x).property
  obtain ⟨F,_,_,midEq,img⟩ := R.join E last (by
    rw [last]; exact fun _ h => meet ⟨h.2,sub h.1⟩)
  rw [← last,← midEq]
  apply Subset.trans _ (interior_mono (show range F.b ⊆ range D.b ∪ range E.b by
    rw [img]; exact union_subset_union_left _ sub))
  rintro _ ⟨z,rfl⟩
  exact surface_annulus_inner (F.b.continuous.isClosedEmbedding F.inj).isEmbedding.toHomeomorph
    z mid (by norm_num [mid]) (by norm_num [mid])

theorem edge_chart {G : Set S} (cl : IsClosed G) (off : Disjoint (range D.b) G) (i : Bool) :
    Nonempty (D.EdgeChart i G) := by
  obtain ⟨E,e,avoid,meet,nb⟩ := D.exterior_band cl off i
  obtain ⟨C,p,q,k,hc,hp,hq,img,zero,uniq⟩ := sleeve_model
  obtain ⟨ck,lk⟩ := inverse_on_unique k shortBand uniq
  rw [img] at ck
  obtain ⟨ce,le⟩ := inverse_on_unique E.b shortBand (fun _ _ _ h => E.inj h)
  let v := E.b ∘ invFun k
  let w := k ∘ invFun E.b
  have eq (a) (h : a ∈ shortBand) : v (k a) = E.b a := congrArg E.b (lk h)
  have ve : v '' C = E.level 0 := by
    rw [← zero,← range_comp]
    exact congrArg range (funext fun z => eq (z,0) zero_ne_one)
  have vi : v '' sleeve C p q = E.b '' shortBand := by
    rw [← img,image_image]
    exact image_congr (fun a ha => eq a ha)
  have inv : LeftInvOn w v (sleeve C p q) := by
    rw [← img]
    rintro _ ⟨a,ha,rfl⟩
    rw [eq a ha]; exact congrArg k (le ha)
  refine ⟨⟨C,p,q,hc,hp,hq,v,w,E.b.continuous.comp_continuousOn ck,inv.injOn,
    by rw [vi]; exact k.continuous.comp_continuousOn ce,inv,ve.trans e,?_,?_,?_⟩⟩
  · rw [vi]; exact avoid.symm.mono_right (image_subset_range _ _)
  · rw [vi,ve]
    exact fun _ h => meet ⟨image_subset_range _ _ h.1,h.2⟩
  · refine ⟨interior (range D.b ∪ range E.b) \ E.level 1,
      isOpen_interior.sdiff (E.closed_level 1),?_,?_⟩
    · intro z
      have m : (D.edge i z).val ∈ E.level 0 := by rw [e]; exact ⟨z,rfl⟩
      refine ⟨nb m,?_⟩
      obtain ⟨x,hx⟩ := m
      rintro ⟨y,hy⟩
      have a : (x,(0:I)) = (y,1) := E.inj (hx.trans hy.symm)
      exact zero_ne_one (Prod.mk.inj a).2
    · rw [vi]
      rintro x ⟨⟨hx,n⟩,m⟩
      obtain ⟨⟨z,t⟩,rfl⟩ := (interior_subset hx).resolve_left m
      exact ⟨(z,t),fun h => n ⟨z,congrArg E.b (Prod.ext rfl (show t = 1 from h).symm)⟩,rfl⟩

theorem one_cap {f g : ℝ → S} (hg : Simple g)
    (core : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (essential : ¬ BoundsDisk (range g))
    {k : C(UnitDisk,D.caps.Space)} (inj : Injective k)
    (bd : k '' {z | ‖z.val‖ = 1} = range (D.beta out))
    {i : Bool} (one : D.cap i ∈ range k)
    (only : ∀ j, D.cap j ∈ range k → j = i) :
    ∃ (W : Set S) (e : Circle × I ≃ₜ W), annulusLevel e 0 = range g ∧
      annulusLevel e 1 = range f := by
  have cl := (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace).isClosed
  exact D.exact_of_chart core essential (D.edge_chart cl out i).some
    (fun _ op near => D.annulus_near_edge out inj bd one only op near)
end Cut
end Surface.Epstein
end
#print axioms Surface.Epstein.Cut.one_cap
