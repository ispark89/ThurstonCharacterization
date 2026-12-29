/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.ArcExchange
public import Foundations.SurfaceTopology.Bigon.InnermostCap

@[expose] public section
open Surface.Separation Surface.Curves
/-! # Exchanging an interval of the first circle for a detour -/
open Set Function Surface Thurston Thurston.Sphere Topology Filter
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Bigon
open Pants
variable {C D P N U V : Set Y} {f : ℝ → Y} {α β : I → Y} {p : Y}

/-- The two connected open arcs of the old circle attach to opposite
frontiers of the crosscut. -/
private theorem cut_choice {A B T : Set Y} (cut : SphereCut C p T U V)
    (a : IsPreconnected A) (b : IsPreconnected B) (eq : A ∪ B = C \ T)
    (more : ∀ W : Set Y, Nonempty (↥W ≃ₜ Circle) → T ⊆ W → (W \ T).Nonempty) :
    ∃ X Z, SphereCut C p T X Z ∧ A ⊆ frontier X ∧ B ⊆ frontier Z := by
  have wholly {R S L : Set Y} (h : SphereCut C p T R S) (co : IsPreconnected L)
      (sub : L ⊆ C \ T) (m : (L ∩ frontier R).Nonempty) : L ⊆ frontier R := by
    by_contra bad
    obtain ⟨y,hy,ny⟩ := not_subset.mp bad
    obtain ⟨x,hx,xr⟩ := m
    have cov : L ⊆ frontier R ∪ frontier S := sub.trans
      (sdiff_subset.trans (subset_union_left.trans h.edges.symm.subset))
    have ys : y ∈ frontier S := (cov hy).resolve_left ny
    obtain ⟨z,hz,zr,zs⟩ := isPreconnected_closed_iff.mp co _ _ isClosed_frontier
      isClosed_frontier cov ⟨x,hx,xr⟩ ⟨y,hy,ys⟩
    exact (sub hz).2 (h.seam.subset ⟨zr,zs⟩)
  have both {R S : Set Y} (h : SphereCut C p T R S) :
      (A ⊆ frontier R ∧ A.Nonempty) ∨ (B ⊆ frontier R ∧ B.Nonempty) := by
    obtain ⟨x,hx,nx⟩ := more _ h.circle_left (h.seam.symm.subset.trans inter_subset_left)
    have xc : x ∈ C := (h.edges.subset (Or.inl hx)).resolve_right nx
    rcases eq.symm.subset ⟨xc,nx⟩ with xa|xb
    · exact Or.inl ⟨wholly h a (subset_union_left.trans eq.subset) ⟨_,xa,hx⟩,_,xa⟩
    · exact Or.inr ⟨wholly h b (subset_union_right.trans eq.subset) ⟨_,xb,hx⟩,_,xb⟩
  rcases both cut with ⟨au,x,xa⟩|⟨bu,x,xb⟩
  · rcases both cut.swap with ⟨av,_⟩|⟨bv,_⟩
    · exact ((eq.subset (Or.inl xa)).2 (cut.seam.subset ⟨au xa,av xa⟩)).elim
    · exact ⟨_,_,cut,au,bv⟩
  · rcases both cut.swap with ⟨av,_⟩|⟨bv,_⟩
    · exact ⟨_,_,cut.swap,av,bu⟩
    · exact ((eq.subset (Or.inr xb)).2 (cut.seam.subset ⟨bu xb,bv xb⟩)).elim

private theorem inside_neighborhood {T : Set Y} (cut : SphereCut C p T U V)
    (con : IsPreconnected Nᶜ) (small : frontier U ⊆ N) (outside : ¬ C ⊆ N) :
    closure U ⊆ N := by
  obtain ⟨x,hx,nx⟩ := not_subset.mp outside
  have miss : x ∉ U := fun h => side_sub _ _ (cut.cover.subset (Or.inl h)).1 hx
  have out : x ∈ (closure U)ᶜ := fun h =>
    nx (small ⟨h,fun m => miss (interior_subset m)⟩)
  have cov : Nᶜ ⊆ (closure U)ᶜ ∪ U := by
    intro y hy
    by_cases h : y ∈ closure U
    · exact Or.inr (by by_contra m; exact hy (small ⟨h,fun i => m (interior_subset i)⟩))
    · exact Or.inl h
  have d : Disjoint (closure U)ᶜ U := disjoint_left.mpr fun _ h u => h (subset_closure u)
  have dis := con.subset_left_of_subset_union isClosed_closure.isOpen_compl cut.open_left
    d cov ⟨x,nx,out⟩
  exact fun y hy => by by_contra ny; exact dis ny hy


/-- Replace one connected open subarc by a detour avoiding D. Only
the removed subarc must meet D. At all surviving intersections the
two germs are unchanged. -/
theorem exchange_detour {T A B : Set Y} (fin : P.Finite) (ec : EssentialCurve P C)
    (cross : CrossesLocally C D) (cut : SphereCut C p T U V)
    (a : IsPreconnected A) (b : IsPreconnected B) (eq : A ∪ B = C \ T)
    (more : ∀ W : Set Y, Nonempty (↥W ≃ₜ Circle) → T ⊆ W → (W \ T).Nonempty)
    (avoid : Disjoint T D) (meet : (A ∩ D).Nonempty)
    (con : IsPreconnected Nᶜ) (small : A ∪ T ⊆ N) (outside : ¬ C ⊆ N)
    (clear : Disjoint N P) :
    ∃ E, CurveIsotopic P C E ∧ CrossesLocally E D ∧ E ∩ D ⊂ C ∩ D := by
  obtain ⟨X,Z,h,ax,bz⟩ := cut_choice cut a b eq more
  have sx : frontier X ⊆ N := by
    intro z hx
    by_cases m : z ∈ T
    · exact small (Or.inr m)
    have c := (h.edges.subset (Or.inl hx)).resolve_right m
    rcases eq.symm.subset ⟨c,m⟩ with l|r
    · exact small (Or.inl l)
    · exact (m (h.seam.subset ⟨hx,bz r⟩)).elim
  have cx : closure X ⊆ N := inside_neighborhood h con sx outside
  have off : Disjoint X C := disjoint_left.mpr fun z hz =>
    side_sub _ _ (h.cover.subset (Or.inl hz)).1
  have iso := arc_exchange fin ec h.circle_right h.open_left h.connected_left
    (clear.mono_left cx) off (by
      refine disjoint_left.mpr fun z hx hz => ?_
      exact (h.cover.subset (Or.inl hx)).2
        ((h.edges.subset (Or.inr hz)).resolve_left (disjoint_left.mp off hx)))
    (fun z hz => (h.edges.subset (Or.inl hz)).imp_right
      (fun m => (h.seam.symm.subset m).2))
    (fun z hz => (h.edges.symm.subset (Or.inl hz.1)).resolve_right hz.2)
    (fun z hz => (h.seam.symm.subset ((h.edges.subset (Or.inr hz.1)).resolve_left hz.2)).1)
  have sub : frontier Z ∩ D ⊆ C ∩ D := fun z hz =>
    ⟨(h.edges.subset (Or.inr hz.1)).resolve_right (disjoint_right.mp avoid hz.2),hz.2⟩
  refine ⟨_,iso,?_,(ssubset_iff_of_subset sub).mpr ?_⟩
  · intro z hz
    obtain ⟨k,sk,ck,l,r⟩ := cross z (sub hz)
    refine ⟨k,sk,ck,?_,r⟩
    have out : z ∈ (frontier X)ᶜ := fun m => disjoint_right.mp avoid hz.2
      (h.seam.subset ⟨m,hz.1⟩)
    filter_upwards [isClosed_frontier.isOpen_compl.mem_nhds out,l] with w hw e
    refine Iff.trans ?_ e
    exact ⟨fun m => (h.edges.subset (Or.inr m)).resolve_right
      (fun i => hw (h.seam.symm.subset i).1),
      fun m => (h.edges.symm.subset (Or.inl m)).resolve_left hw⟩
  · obtain ⟨z,hz,zd⟩ := meet
    exact ⟨z,⟨(eq.subset (Or.inl hz)).1,zd⟩,fun h' =>
      disjoint_right.mp avoid zd (h.seam.subset ⟨ax hz,h'.1⟩)⟩

end Surface.Bigon
end
