/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinDivide
public import Foundations.SurfaceTopology.Epstein.EpsteinDetect
public import Foundations.SurfaceTopology.Epstein.EpsteinRecurse
public import Foundations.SurfaceTopology.Epstein.EpsteinFront
public import Foundations.SurfaceTopology.Epstein.EpsteinSeparate
@[expose] public section
open HyperbolicSurface.Representatives
open Set Function Topology Surface Thurston Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {A B C D U V W : Set S}


variable [T2Space S] [ChartedSpace Plane S]

theorem select_chord (r : Region U) (h : RegularOn (closure U))
    (d : Split D A B) (j : Jordan D) (miss : (D \ U).Nontrivial)
    {x y : S} (hx : x ∈ U ∩ A) (hy : y ∈ U ∩ B) :
    ∃ T V W, Chord U T V W ∧ T ⊆ D ∧
      ((x ∈ V ∧ y ∈ W) ∨ (x ∈ W ∧ y ∈ V)) := by
  let F : ↥(D ∩ U) → Set S := fun z => connectedComponentIn (D ∩ U) z.val
  let J := ↥(range F)
  have spec (i : J) : ∃ V W, Chord U i.val V W ∧ i.val ⊆ D := by
    obtain ⟨z,e⟩ := i.property
    obtain ⟨a,ca,ia,sa,ta,arc,_⟩ := open_arc j r.op miss z.property
    change a '' Ioo (0:I) 1 = F z at arc
    have t : F z ⊆ D ∩ U := connectedComponentIn_subset _ _
    obtain ⟨V,W,b⟩ := subdivision r h ca ia sa ta
      (arc.subset.trans (t.trans inter_subset_right))
    rw [arc,e] at b
    exact ⟨V,W,b,e.symm.subset.trans (t.trans inter_subset_left)⟩
  choose V W cut sub using spec
  have uniq : ∀ z ∈ D ∩ U, ∃ i, z ∈ frontier (V i) ∧
      (∀ k, z ∈ frontier (V k) → k = i) ∧
      ∀ᶠ y in 𝓝 z, y ∈ D → y ∈ frontier (V i) := by
    intro z hz
    let i : J := ⟨F ⟨z,hz⟩,mem_range_self _⟩
    refine ⟨i,((cut i).seam.symm.subset (mem_connectedComponentIn hz)).1,?_,?_⟩
    · intro k hk
      obtain ⟨w,e⟩ := k.property
      apply Subtype.ext
      exact e.symm.trans (connectedComponentIn_eq
        (e.symm.subset ((cut k).seam.subset ⟨hk,hz.2⟩)))
    · filter_upwards [arc_near j r.op hz] with y hy hD
      exact ((cut i).seam.symm.subset (hy hD)).1
  obtain ⟨i,sep⟩ := detects r d j V W (fun i => (cut i).left)
    (fun i => (cut i).right) (fun i => (cut i).dis)
    (fun i => by rw [(cut i).seam]; exact (cut i).cover)
    (fun i => (cut i).seam.subset.trans (sub i)) uniq hx hy
  exact ⟨i.val,V i,W i,cut i,sub i,sep⟩

theorem Region.disk (r : Region U) (h : RegularOn (closure U))
    (k : IsCompact (closure U)) : IsDiskRegion U := by
  refine disk_finite (reduce_charts ?_) r h k
  intro U' D' A' B' a b c d e x y u v
  exact select_chord a b c d e u v

/-- A compact non-disk with one Jordan boundary contains a Jordan
curve which does not separate the surrounding surface. -/
theorem Region.nonseparating [ConnectedSpace S] (r : Region U)
    (k : IsCompact (closure U)) (n : ¬ IsDiskRegion U) :
    ∃ C : Set S, Jordan C ∧ C ⊆ closure U ∧ IsPreconnected Cᶜ := by
  by_contra no
  exact n (r.disk (fun C j m => split_of_sep j.sides j (fun v => no ⟨C,j,m,v⟩)) k)

theorem regular_simply [SimplyConnectedSpace S] (N : Set S) : RegularOn N :=
  fun _ j _ => split_of_sep j.sides j (jordan_separates j j.sides)

omit [T2Space S] [ChartedSpace Plane S] in
/-- Restrict connectedness to the closed side. The rim is connected
and the curve misses the rim. -/
theorem Region.restrict_complement (r : Region U) (m : C ⊆ U)
    (c : IsPreconnected Cᶜ) : IsPreconnected (closure U \ C) := by
  have rim : frontier U ⊆ closure U \ C :=
    fun _ i => ⟨frontier_subset_closure i,fun b => r.split.off (m b) i⟩
  intro P Q op oq cover hp hq
  by_contra no
  have one_side {A B : Set S} (a : IsOpen A) (b : IsOpen B)
      (ab : closure U \ C ⊆ A ∪ B) (ha : ((closure U \ C) ∩ A).Nonempty)
      (hb : ((closure U \ C) ∩ B).Nonempty)
      (miss : ¬ ((closure U \ C) ∩ (A ∩ B)).Nonempty)
      (i : (frontier U ∩ A).Nonempty) : False := by
    have n : Disjoint (frontier U) B := by
      refine disjoint_left.mpr fun x hx xb => ?_
      obtain ⟨y,hy,ay,by'⟩ := r.rim.con.isPreconnected A B a b (rim.trans ab) i ⟨x,hx,xb⟩
      exact miss ⟨y,rim hy,ay,by'⟩
    have inside {x} (h : x ∈ closure U) (g : x ∈ B) : x ∈ U := by
      by_contra k
      exact disjoint_left.mp n ⟨h,fun e => k (interior_subset e)⟩ g
    have cov : Cᶜ ⊆ (A ∪ (closure U)ᶜ) ∪ (B ∩ U) := by
      intro x hx
      by_cases u : x ∈ closure U
      · rcases ab ⟨u,hx⟩ with l|l
        · exact .inl (.inl l)
        · exact .inr ⟨l,inside u l⟩
      exact .inl (.inr u)
    obtain ⟨p,pm,pa⟩ := ha
    obtain ⟨q,qm,qb⟩ := hb
    obtain ⟨z,hz,za,zb,zu⟩ := c _ _ (a.union isClosed_closure.isOpen_compl)
      (b.inter r.op) cov ⟨p,pm.2,Or.inl pa⟩ ⟨q,qm.2,qb,inside qm.1 qb⟩
    exact miss ⟨z,⟨subset_closure zu,hz⟩,za.resolve_right (fun h => h (subset_closure zu)),zb⟩
  obtain ⟨x,hx⟩ := r.rim.con.nonempty
  rcases cover (rim hx) with h|h
  · exact one_side op oq cover hp hq no ⟨x,hx,h⟩
  · exact one_side oq op (cover.trans (union_comm _ _).subset) hq hp
      (by rw [inter_comm Q P]; exact no) ⟨x,hx,h⟩

/-- The only use of pushing a boundary inward is to place the new curve
strictly inside the original region. The disk theorem does not need it. -/
theorem Region.internal_nonseparating [ConnectedSpace S] (r : Region U)
    (k : IsCompact (closure U)) (n : ¬ IsDiskRegion U)
    (push : ∃ e : S ≃ₜ S, e '' closure U ⊆ U) :
    ∃ T : Set S, Jordan T ∧ T ⊆ U ∧ IsPreconnected (closure U \ T) := by
  obtain ⟨C,j,m,c⟩ := r.nonseparating k n
  obtain ⟨e,sub⟩ := push
  have small := (image_mono m).trans sub
  have eq : e '' Cᶜ = (e '' C)ᶜ := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp only [e.injective.mem_set_image,mem_compl_iff]
  refine ⟨e '' C,⟨(e.image C).symm.trans j.some⟩,small,r.restrict_complement small ?_⟩
  rw [← eq]
  exact c.image e e.continuous.continuousOn

end Surface.Epstein
end

