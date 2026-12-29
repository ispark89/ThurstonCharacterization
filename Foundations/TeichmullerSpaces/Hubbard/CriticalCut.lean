/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ConeBoundary

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {p x y : X}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem leaf_self (q : QuadraticDifferential P) (x : X) : x ∈ horizontalLeaf q x :=
  fun _ _ h => h

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem leaf_eq (hy : y ∈ horizontalLeaf q x) : horizontalLeaf q y = horizontalLeaf q x := by
  have back : x ∈ horizontalLeaf q y := by
    intro L sat h
    by_contra miss
    apply hy Lᶜ _ miss h
    intro D f op nf z w e seg hz hw
    exact hz (sat op nf e.symm (by rw [segment_symm]; exact seg) hw)
  exact subset_antisymm (fun _ h => h _ (leaf_sat x) hy) (fun _ h => h _ (leaf_sat y) back)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem leaf_regular (reg : x ∉ singularSet q) :
    Disjoint (horizontalLeaf q x) (singularSet q) := by
  apply disjoint_left.mpr
  intro y hy
  exact hy (singularSet q)ᶜ (fun {_ _} _ nf {_ _} _ s _ =>
    nf.avoids_singularSet (s (right_mem_segment ℝ _ _))) reg

/-- A regular horizontal leaf closed off the singular set, with at
least one singular end. The endpoint set may be a singleton. -/
def CriticalLeaf (q : QuadraticDifferential P) (A : Set X) : Prop :=
  (∃ x ∉ singularSet q, A = horizontalLeaf q x) ∧
  closure A \ A ⊆ singularSet q ∧ (closure A \ A).Nonempty

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem closed_leaf_sat {A : Set X} (sat : HorizontalSaturated q A)
    (ends : closure A \ A ⊆ singularSet q) : HorizontalSaturated q (closure A) := by
  intro D f op nf z w e s h
  apply subset_closure
  apply sat op nf e s
  by_contra bad
  exact nf.avoids_singularSet (s (left_mem_segment ℝ _ _)) (ends ⟨h,bad⟩)
theorem horizontal_section_finite (n : ℕ) (hn : 0 < n) (r : ℝ) :
    Set.Finite {z : ℂ | z^n = (r:ℂ)} := by
  let p : Polynomial ℂ := Polynomial.X^n - Polynomial.C (r:ℂ)
  have nz : p ≠ 0 := by
    intro e
    have h := congrArg (fun p : Polynomial ℂ => p.coeff n) e
    have hn0 : n ≠ 0 := hn.ne'
    rw [show p.coeff n = 1 by
      change (Polynomial.X^n - Polynomial.C (r:ℂ)).coeff n = 1
      rw [Polynomial.coeff_sub,Polynomial.coeff_X_pow_self,Polynomial.coeff_C]
      simp [hn0],Polynomial.coeff_zero] at h
    exact one_ne_zero h
  apply (Polynomial.finite_setOfPred_isRoot nz).subset
  intro z hz
  change z^n = (r:ℂ) at hz
  change Polynomial.eval z p = 0
  simp [p,hz]

variable [CompactSpace X] [ConnectedSpace X] (nz : ∃ x, x ∉ q.zeroLocus)
include nz

theorem critical_at_finite (p : X) :
    {A : Set X | CriticalLeaf q A ∧ p ∈ closure A \ A}.Finite := by
  obtain ⟨C⟩ := coneCoordinate_of_nonzero nz p
  obtain ⟨L,r,rp,lp,lc,src,reg,inside⟩ := cone_cutoff nz C
  let T := {y ∈ L | C.squaredCoord y = (r:ℂ)}
  have ft : T.Finite := by
    apply Set.Finite.of_finite_image (f := C.ζ ∘ C.e.val) _
      (C.surfaceCoord_inj.mono (show T ⊆ C.surfaceDomain from fun _ h => src h.1))
    apply (horizontal_section_finite C.n C.pos r).subset
    rintro _ ⟨y,hy,rfl⟩
    exact hy.2
  apply (ft.image (horizontalLeaf q)).subset
  rintro A ⟨⟨⟨x,xr,rfl⟩,ends,_⟩,pc,pa⟩
  let A := horizontalLeaf q x
  let K := L ∩ (fun y => ‖C.squaredCoord y‖) ⁻¹' {r} ∩ closure A
  have kc : IsCompact K := (lc.of_isClosed_subset
    ((C.squaredCoord_continuousOn.norm.mono src).preimage_isClosed_of_isClosed
      lc.isClosed (isClosed_singleton (x := r))) inter_subset_left).inter_right isClosed_closure
  have cs := (kc.image_of_continuousOn ((altitude_cont C).mono
    (inter_subset_left.trans (inter_subset_left.trans src)))).isClosed
  have small := C.squaredCoord_continuousOn.norm.continuousAt
    (C.surfaceDomain_open.mem_nhds C.surfaceDomain_mem)
  have hit : altitude C p ∈ altitude C '' K := by
    apply cs.mem_of_frequently_of_tendsto _
      ((altitude_cont C).continuousAt (C.surfaceDomain_open.mem_nhds C.surfaceDomain_mem)).tendsto
    apply ((mem_closure_iff_frequently.mp pc).and_eventually
      ((show ∀ᶠ y in 𝓝 p, y ∈ L from lp).and
        (show ∀ᶠ y in 𝓝 p, ‖C.squaredCoord y‖ < r from
          small (gt_mem_nhds (by simpa [C.squaredCoord_zero]))))).mono
    rintro y ⟨ya,yl,yr⟩
    obtain ⟨z,⟨zl,za⟩,eq,zr⟩ := reaches_section C
      (closed_leaf_sat (leaf_sat x) ends) isClosed_closure lc src reg inside
      ⟨yl,subset_closure ya⟩ (fun e => pa (e ▸ ya)) yr.le
    exact ⟨z,⟨⟨zl,zr⟩,za⟩,eq⟩
  obtain ⟨y,⟨⟨yl,yr⟩,yc⟩,eq⟩ := hit
  change ‖C.squaredCoord y‖ = r at yr
  have ne : y ≠ p := by
    intro e; rw [e,C.squaredCoord_zero,norm_zero] at yr; exact rp.ne yr
  have ya : y ∈ A := by
    by_contra bad
    exact reg y yl ne (ends ⟨yc,bad⟩)
  refine ⟨y,⟨yl,?_⟩,leaf_eq ya⟩
  simp [altitude,C.squaredCoord_zero,yr] at eq
  have re : (C.squaredCoord y).re = r := by linarith
  apply Complex.ext
  · exact re
  · rw [ofReal_im]
    have h := Complex.sq_norm_sub_sq_re (C.squaredCoord y)
    rw [yr,re] at h
    nlinarith

theorem finite_critical : {A : Set X | CriticalLeaf q A}.Finite := by
  apply ((singularSet_finite nz).biUnion (fun p _ => critical_at_finite nz p)).subset
  intro A h
  obtain ⟨p,hp⟩ := h.2.2
  exact mem_iUnion₂.mpr ⟨p,h.2.1 hp,h,hp⟩

omit nz in
def criticalGraph (q : QuadraticDifferential P) : Set X :=
  singularSet q ∪ ⋃ A ∈ {A | CriticalLeaf q A}, A

theorem criticalGraph_compact : IsCompact (criticalGraph q) := by
  have e : criticalGraph q = singularSet q ∪ ⋃ A ∈ {A | CriticalLeaf q A}, closure A := by
    refine subset_antisymm (union_subset_union_right _ (iUnion₂_mono fun _ _ => subset_closure)) ?_
    apply union_subset subset_union_left
    refine iUnion₂_subset fun A h y hy => ?_
    by_cases ya : y ∈ A
    · exact Or.inr (mem_iUnion₂.mpr ⟨A,h,ya⟩)
    · exact Or.inl (h.2.1 ⟨hy,ya⟩)
  rw [e]
  exact (singularSet_finite nz).isCompact.union
    ((finite_critical nz).isCompact_biUnion fun _ _ => isClosed_closure.isCompact)

omit nz [CompactSpace X] [ConnectedSpace X] [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem leaf_preconnected (q : QuadraticDifferential P) (x : X) :
    IsPreconnected (horizontalLeaf q x) := by
  let L := horizontalLeaf q x
  suffices L = connectedComponentIn L x by
    change IsPreconnected L
    rw [this]
    exact isPreconnected_connectedComponentIn
  refine subset_antisymm ?_ (connectedComponentIn_subset _ _)
  intro y hy
  apply hy _ _ (mem_connectedComponentIn (leaf_self q x))
  intro D f op nf z w e s hz
  have sub : f '' segment ℝ z w ⊆ L := by
    rintro _ ⟨u,hu,rfl⟩
    have eq : z.im = u.im := by
      obtain ⟨a,b,_,_,ab,rfl⟩ := hu
      simp [← e]; rw [← add_mul,ab,one_mul]
    exact leaf_sat x op nf eq (((convex_segment z w).segment_subset
      (left_mem_segment ℝ z w) hu).trans s) (connectedComponentIn_subset _ _ hz)
  rw [connectedComponentIn_eq hz]
  exact ((convex_segment z w).isPreconnected.image f
    (nf.hol.continuousOn.mono s)).subset_connectedComponentIn
      (mem_image_of_mem f (left_mem_segment ℝ z w)) sub
        (mem_image_of_mem f (right_mem_segment ℝ z w))

omit nz [CompactSpace X] [ConnectedSpace X] [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem outside_cut (hx : x ∉ criticalGraph q) :
    horizontalLeaf q x ⊆ (criticalGraph q)ᶜ := by
  intro y hy
  rintro (ys|hit)
  · exact disjoint_left.mp (leaf_regular (fun h => hx (.inl h))) hy ys
  obtain ⟨A,h,ya⟩ := mem_iUnion₂.mp hit
  obtain ⟨z,_,rfl⟩ := h.1
  apply hx
  right
  refine mem_iUnion₂.mpr ⟨_,h,?_⟩
  rw [← leaf_eq ya,leaf_eq hy]
  exact leaf_self _ _

theorem cut_component [LocallyConnectedSpace X] (hx : x ∉ criticalGraph q) :
    let Y := connectedComponentIn (criticalGraph q)ᶜ x
    IsOpen Y ∧ IsConnected Y ∧ HorizontalSaturated q Y ∧ frontier Y ⊆ criticalGraph q := by
  let F := (criticalGraph q)ᶜ
  have op : IsOpen F := (criticalGraph_compact nz).isClosed.isOpen_compl
  refine ⟨op.connectedComponentIn,⟨⟨x,mem_connectedComponentIn hx⟩,
    isPreconnected_connectedComponentIn⟩,?_,?_⟩
  · intro D f od nf z w e s hz
    rw [connectedComponentIn_eq hz]
    apply (leaf_preconnected q (f z)).subset_connectedComponentIn (leaf_self _ _)
      (outside_cut (connectedComponentIn_subset F x hz))
    exact leaf_sat (f z) od nf e s (leaf_self _ _)
  · rintro y ⟨yc,yn⟩
    by_contra yf
    obtain ⟨z,zy,zx⟩ := mem_closure_iff_nhds.mp yc _
      (op.connectedComponentIn.mem_nhds (mem_connectedComponentIn (show y ∈ F from yf)))
    apply yn
    rw [op.connectedComponentIn.interior_eq,connectedComponentIn_eq zx,← connectedComponentIn_eq zy]
    exact mem_connectedComponentIn yf

omit nz [ConnectedSpace X] [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem cut_alternative (hx : x ∉ criticalGraph q) :
    IsCompact (horizontalLeaf q x) ∨
    ∃ y ∈ closure (horizontalLeaf q x), y ∉ horizontalLeaf q x ∧ y ∉ singularSet q := by
  by_cases e : (closure (horizontalLeaf q x) \ horizontalLeaf q x).Nonempty
  · right
    by_contra bad
    apply hx
    right
    refine mem_iUnion₂.mpr ⟨_,⟨⟨x,fun h => hx (.inl h),rfl⟩,?_,e⟩,leaf_self _ _⟩
    exact fun y hy => Classical.byContradiction fun ys => bad ⟨y,hy.1,hy.2,ys⟩
  · left
    exact (isClosed_of_closure_subset (fun y hy => Classical.byContradiction fun h => e ⟨y,hy,h⟩)).isCompact

end Teichmuller.Hubbard
