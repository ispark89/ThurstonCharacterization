/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinTopological
public import Foundations.SurfaceTopology.Epstein.EpsteinAutoCollar

/-! # Compact support for isotopies of essential circles

A parallel circle to one time slice stays disjoint from nearby
slices. The annulus theorem supplies a compactly supported isotopy
from each nearby slice to that parallel circle. Connectedness of
the time interval finishes the argument. -/
@[expose] public section
open Surface.Annulus Surface.Bigon
open Set Function Surface Thurston Topology Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {A B C D : Set S}

private def BoundedMove (A B : Set S) :=
  ∃ K : Set S, IsCompact K ∧ A ⊆ K ∧ B ⊆ K ∧ CurveIsotopic Kᶜ A B

private theorem BoundedMove.symm (m : BoundedMove A B) : BoundedMove B A := by
  obtain ⟨K,k,a,b,i⟩ := m
  exact ⟨K,k,b,a,i.symm⟩

private theorem forget_rel {P Q : Set S} (m : CurveIsotopic P A B) (s : Q ⊆ P) :
    CurveIsotopic Q A B := by
  obtain ⟨u,⟨H,h⟩,eq⟩ := m
  exact ⟨u,⟨{toHomotopy := H.toHomotopy,prop' := fun t _ q => H.eq_fst t (s q)},h⟩,eq⟩

private theorem BoundedMove.trans (m : BoundedMove A B) (n : BoundedMove B C) :
    BoundedMove A C := by
  obtain ⟨K,k,a,_,i⟩ := m
  obtain ⟨L,l,_,c,j⟩ := n
  exact ⟨K ∪ L,k.union l,a.trans subset_union_left,c.trans subset_union_right,
    (forget_rel i (compl_subset_compl.mpr subset_union_left)).trans
      (forget_rel j (compl_subset_compl.mpr subset_union_right))⟩

private theorem BoundedMove.forget (m : BoundedMove A B) : CurveIsotopic ∅ A B := by
  obtain ⟨_,_,_,_,i⟩ := m
  exact forget_rel i (empty_subset _)

variable [T2Space S] [ChartedSpace Plane S]

private theorem on_annulus (e : Circle × I ≃ₜ A) :
    BoundedMove (annulusLevel e 0) (annulusLevel e 1) := by
  let := ChartedSpace.locallyCompactSpace Plane S
  have k := isCompact_iff_compactSpace.mpr e.compactSpace
  obtain ⟨K,ck,m,_⟩ := exists_compact_between k isOpen_univ (subset_univ _)
  have s (t) : annulusLevel e t ⊆ K := by
    rintro _ ⟨z,rfl⟩
    exact interior_subset (m (e (z,t)).property)
  exact ⟨K,ck,s 0,s 1,forget_rel (surface_annulus_boundary_isotopic_general e
    isOpen_interior.isClosed_compl (disjoint_compl_right.mono_left m))
    (compl_subset_compl.mpr interior_subset)⟩

private theorem bounded_parallel (b : Bicollar A) :
    ∃ D, BoundedMove A D ∧ Disjoint A D := by
  obtain ⟨c,ic,eq⟩ := b
  let u (p : Circle × I) := c (p.1,p.2.val)
  have cu : Continuous u :=
    c.continuous.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have iu : Injective u := fun p q h => Prod.ext (Prod.mk.inj (ic h)).1
    (Subtype.ext (congrArg Prod.snd (ic h)))
  let e := (cu.isClosedEmbedding iu).isEmbedding.toHomeomorph
  have v : annulusLevel e 0 = A := eq
  rw [← v]
  refine ⟨_,on_annulus e,disjoint_left.mpr ?_⟩
  rintro _ ⟨a,rfl⟩ ⟨b,h⟩
  exact one_ne_zero (congrArg Prod.snd (iu h))

variable [SecondCountableTopology S] [OrientedSurface S]

private theorem bounded_join (j : Jordan A) (i : CurveIsotopic ∅ A B)
    (d : Disjoint A B) (n : ¬ BoundsDisk B) : BoundedMove A B := by
  let e := j.some.symm
  let l := (CurveIsotopic.jordan_circle i j).some.symm
  have f := walk_simple e
  have g := walk_simple l
  rw [← walk_range e,← walk_range l] at i d ⊢
  rw [← walk_range l] at n
  have p := of_iso f g (fun _ h => h) i
  obtain ⟨T,u,a,b⟩ := annulus_of_disjoint f g p (bicollar_of_disjoint f g p d) d n
  rw [← a,← b]
  exact (on_annulus u).symm

/-- A two-sided, essential circle moving by an ambient isotopy
also admits a compactly supported isotopy to its final image. -/
theorem compact_upgrade {f g : ℝ → S}
    (_hf : Simple f) (hg : Simple g) (bg : Bicollar (range g)) (n : ¬ BoundsDisk (range g))
    (iso : CurveIsotopic ∅ (range f) (range g)) :
    ∃ K : Set S, IsCompact K ∧ range f ⊆ K ∧ range g ⊆ K ∧
      CurveIsotopic Kᶜ (range f) (range g) := by
  obtain ⟨v,⟨H,hH⟩,finish⟩ := iso.symm
  let a (t : I) := (hH t).homeomorph (fun x => H (t,x))
  let R (t : I) := a t '' range g
  have slice (t : I) : CurveIsotopic ∅ (range g) (R t) := by
    let G : ContinuousMap.HomotopyRel (Homeomorph.refl S).toContinuousMap
        (a t).toContinuousMap ∅ :=
      { toFun := fun z => H (Icc.convexComb 0 t z.1,z.2)
        continuous_toFun := H.continuous.comp (by unfold Icc.convexComb; fun_prop)
        map_zero_left := fun x => by rw [Icc.convexComb_zero]; exact H.apply_zero x
        map_one_left := fun x => by rw [Icc.convexComb_one]; rfl
        prop' := fun _ _ h => h.elim }
    exact ⟨a t,⟨G,fun u => hH (Icc.convexComb 0 t u)⟩,rfl⟩
  have near (t : I) : ∀ᶠ s in 𝓝 t, BoundedMove (R t) (R s) := by
    obtain ⟨D,bt,dt⟩ := bounded_parallel (bg.map_injective (a t).continuous (a t).injective)
    have jd := CurveIsotopic.jordan_circle ((slice t).trans bt.forget) hg.circle
    have op := (Jordan.compact jd).isClosed.isOpen_compl
    have tube : {t} ×ˢ range g ⊆ H ⁻¹' Dᶜ := by
      rintro ⟨u,x⟩ ⟨(rfl : u = t),hx⟩
      exact disjoint_left.mp dt (mem_image_of_mem (a _) hx)
    obtain ⟨U,V,o,_,m,w,k⟩ := generalized_tube_lemma isCompact_singleton (Jordan.compact hg.circle)
      (op.preimage H.continuous) tube
    filter_upwards [o.mem_nhds (m (mem_singleton _))] with s hs
    have d : Disjoint D (R s) := by
      refine disjoint_right.mpr ?_
      rintro _ ⟨x,hx,rfl⟩
      exact k (show (s,x) ∈ U ×ˢ V from ⟨hs,w hx⟩)
    have i := bt.forget.symm.trans ((slice t).symm.trans (slice s))
    exact bt.trans (bounded_join jd i d (fun b => n (b.of_isotopic (slice s).symm)))
  have seg : BoundedMove (R 1) (R 0) := isPreconnected_univ.induction₂
    (fun t s => BoundedMove (R t) (R s))
    (fun t _ => (near t).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ p q => p.trans q) (fun _ _ _ _ p => p.symm) (mem_univ _) (mem_univ _)
  have m : R 0 = range g := by
    have i : a 0 = Homeomorph.refl S := Homeomorph.ext H.apply_zero
    unfold R
    rw [i]; exact image_id _
  have k : R 1 = range f := by
    have i : a 1 = v := Homeomorph.ext H.apply_one
    unfold R
    rwa [i]
  rw [k,m] at seg
  exact seg

end Surface.Epstein
end

