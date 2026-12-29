/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.CriticalCut

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {W : Set X} [CompactSpace X] [ConnectedSpace X]
  (cover : BoxCover q J W) (cl : IsClosed J) (ends : (J \ interior (closure W)).Finite)
  (nz : ∃ x, x ∉ q.zeroLocus)
include cover cl ends

omit [CompactSpace X] [ConnectedSpace X] in
theorem BoxCover.finite_leaf_image {K : Set X} (kc : IsCompact K)
    (bd : K ⊆ frontier (closure W)) (reg : Disjoint K (singularSet q)) :
    (horizontalLeaf q '' K).Finite := by
  obtain ⟨T,ft,_,sub⟩ := cover.finite_regular_cover cl ends kc bd reg
  apply (ft.image (horizontalLeaf q)).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (sub hx)
  exact ⟨y,hy,(leaf_eq h).symm⟩

include nz
theorem BoxCover.finite_frontier :
    (horizontalLeaf q '' frontier (closure W)).Finite := by
  let B := frontier (closure W)
  refine (show IsCompact B from isClosed_frontier.isCompact).induction_on
    (p := fun A => (horizontalLeaf q '' A).Finite) (by simp)
    (fun _ _ sub h => h.subset (image_mono sub)) ?_ ?_
  · intro A D a b
    rw [image_union]; exact a.union b
  intro p hp
  obtain ⟨C⟩ := coneCoordinate_of_nonzero nz p
  obtain ⟨L,r,rp,lp,lc,src,reg,inside⟩ := cone_cutoff nz C
  by_cases ps : p ∈ singularSet q
  case neg =>
    exact ⟨L ∩ B,inter_mem (mem_nhdsWithin_of_mem_nhds lp) self_mem_nhdsWithin,
      cover.finite_leaf_image cl ends (lc.inter_right isClosed_frontier)
        inter_subset_right (disjoint_left.mpr fun x h => by
          by_cases e : x = p
          · exact e.symm ▸ ps
          · exact reg x h.1 e)⟩
  let T := L ∩ (fun x => ‖C.squaredCoord x‖) ⁻¹' {r} ∩ B
  have tc : IsCompact T := (lc.of_isClosed_subset
    ((C.squaredCoord_continuousOn.norm.mono src).preimage_isClosed_of_isClosed
      lc.isClosed (isClosed_singleton (x := r))) inter_subset_left).inter_right isClosed_frontier
  have off : Disjoint T (singularSet q) := by
    apply disjoint_left.mpr
    rintro x ⟨⟨xl,xe⟩,_⟩
    apply reg x xl
    change ‖C.squaredCoord x‖ = r at xe
    intro h
    rw [h,C.squaredCoord_zero,norm_zero] at xe
    exact rp.ne xe
  have ft := cover.finite_leaf_image cl ends tc inter_subset_right off
  have small := C.squaredCoord_continuousOn.norm.continuousAt
    (C.surfaceDomain_open.mem_nhds C.surfaceDomain_mem)
  let N := L ∩ {x | ‖C.squaredCoord x‖ < r}
  have n : N ∈ 𝓝 p := inter_mem lp (small (gt_mem_nhds (by simpa [C.squaredCoord_zero])))
  refine ⟨N ∩ B,inter_mem (mem_nhdsWithin_of_mem_nhds n) self_mem_nhdsWithin,
    (ft.insert (horizontalLeaf q p)).subset ?_⟩
  rintro _ ⟨x,⟨⟨xl,xr⟩,xb⟩,rfl⟩
  by_cases e : x = p
  · exact Or.inl (congrArg _ e)
  right
  have sub : horizontalLeaf q x ⊆ B := fun _ h => h _ (cover.saturated cl ends) xb
  have a := cover.leaf_accumulation cl ends sub (leaf_sat x)
  obtain ⟨y,⟨yl,yc⟩,_,yr⟩ := reaches_section C (closed_leaf_sat (leaf_sat x) a)
    isClosed_closure lc src reg inside ⟨xl,subset_closure (leaf_self _ _)⟩ e (le_of_lt xr)
  have yt : y ∈ T := ⟨⟨yl,yr⟩,closure_minimal sub isClosed_frontier yc⟩
  have h : y ∈ horizontalLeaf q x := by
    by_contra miss
    exact disjoint_left.mp off yt (a ⟨yc,miss⟩)
  exact ⟨y,yt,leaf_eq h⟩

theorem BoxCover.frontier_decomposition :
    ∃ S : Set X, ∃ E : Set (Set X), S.Finite ∧ S ⊆ singularSet q ∧ E.Finite ∧
      E.PairwiseDisjoint id ∧
      (∀ A ∈ E, IsPreconnected A ∧ Disjoint A (singularSet q) ∧
        (CriticalLeaf q A ∨ (IsCompact A ∧ ∃ x, A = horizontalLeaf q x))) ∧
      frontier (closure W) = S ∪ ⋃ A ∈ E, closure A := by
  let B := frontier (closure W)
  let E := horizontalLeaf q '' (B \ singularSet q)
  refine ⟨B ∩ singularSet q,E,(singularSet_finite nz).subset inter_subset_right,
    inter_subset_right,(cover.finite_frontier cl ends nz).subset (image_mono sdiff_subset),?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ ne
    exact disjoint_left.mpr fun z hx hy => ne ((leaf_eq hx).symm.trans (leaf_eq hy))
  · rintro _ ⟨x,⟨xb,xr⟩,rfl⟩
    refine ⟨leaf_preconnected _ _,leaf_regular xr,?_⟩
    have sub : horizontalLeaf q x ⊆ B := fun _ h => h _ (cover.saturated cl ends) xb
    by_cases h : (closure (horizontalLeaf q x) \ horizontalLeaf q x).Nonempty
    · exact Or.inl ⟨⟨x,xr,rfl⟩,cover.leaf_accumulation cl ends sub (leaf_sat x),h⟩
    exact Or.inr ⟨(isClosed_of_closure_subset (fun y hy => Classical.byContradiction
      fun miss => h ⟨y,hy,miss⟩)).isCompact,x,rfl⟩
  · refine subset_antisymm ?_ (union_subset inter_subset_left ?_)
    · intro x hx
      by_cases h : x ∈ singularSet q
      · exact Or.inl ⟨hx,h⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨_,⟨x,⟨hx,h⟩,rfl⟩,subset_closure (leaf_self q x)⟩)
    · apply iUnion₂_subset
      rintro _ ⟨x,hx,rfl⟩
      exact closure_minimal (fun _ h => h _ (cover.saturated cl ends) hx.1) isClosed_frontier

/- The only remaining dynamical premise is absence of compact regular
leaves in the component. No separate recurrence hypothesis is needed. -/
omit nz [ConnectedSpace X] in
theorem BoxCover.fill_cut {Y : Set X} (conn : IsPreconnected Y)
    (meet : (Y ∩ W).Nonempty)
    (off : ∀ x ∈ Y, x ∉ singularSet q → x ∉ criticalGraph q)
    (nonperiodic : ∀ x ∈ Y, x ∉ singularSet q → ¬ IsCompact (horizontalLeaf q x))
    (regular : Disjoint Y (singularSet q)) :
    closure Y ⊆ closure W := by
  apply cover.cover_component cl ends conn meet
  intro x hx
  have r := disjoint_left.mp regular hx
  exact (cut_alternative (off x hx r)).resolve_left (nonperiodic x hx r)

end Teichmuller.Hubbard
