/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FiniteFrontier
public import TeichmullerSpace.JordanPuncture

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {A Y W : Set X} {x : X}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem HorizontalSaturated.compl (sat : HorizontalSaturated q A) :
    HorizontalSaturated q Aᶜ := by
  intro D f op nf z w e s hz hw
  exact hz (sat op nf e.symm (by rw [segment_symm]; exact s) hw)

omit [T2Space X] in
theorem HorizontalSaturated.closure_sat (sat : HorizontalSaturated q A) :
    HorizontalSaturated q (closure A) := by
  intro D f op nf z w e s hz
  have kc : IsCompact (segment ℝ z w) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r,rp,sub⟩ := kc.exists_thickening_subset_open op s
  let τ := fun v : ℂ => v + (w-z)
  have ct : Continuous τ := continuous_id.add continuous_const
  have tw : Tendsto τ (𝓝 z) (𝓝 w) := by simpa [τ] using ct.continuousAt (x := z) |>.tendsto
  have fr := mem_closure_iff_frequently.mp hz
  rw [← nf.map_nhds op (s (left_mem_segment ℝ _ _))] at fr
  have fr' : ∃ᶠ v in 𝓝 z, f v ∈ A := fr
  apply mem_closure_iff_nhds.mpr
  intro N hn
  have fw := nf.hol.continuousOn.continuousAt (op.mem_nhds (s (right_mem_segment ℝ _ _)))
  obtain ⟨v,va,vb,vn⟩ := (fr'.and_eventually ((show ∀ᶠ v in 𝓝 z, v ∈ Metric.ball z r
    from Metric.ball_mem_nhds z rp).and (show ∀ᶠ v in 𝓝 z, f (τ v) ∈ N from tw (fw hn)))).exists
  refine ⟨_,vn,sat op nf (by simp [τ,← e]) ?_ va⟩
  apply Subset.trans _ sub
  apply (convex_segment z w).thickening r |>.segment_subset
  · exact Metric.mem_thickening_iff.mpr ⟨z,left_mem_segment ℝ _ _,vb⟩
  · refine Metric.mem_thickening_iff.mpr ⟨w,right_mem_segment ℝ _ _,?_⟩
    simpa [τ,dist_eq_norm,Metric.mem_ball,show v+(w-z)-w = v-z by ring] using vb

def cutSet (q : QuadraticDifferential P) :=
  ⋃ A ∈ {A | CriticalLeaf q A}, closure A

omit [T2Space X] in
theorem cutSet_sat (q : QuadraticDifferential P) : HorizontalSaturated q (cutSet q) := by
  intro D f op nf z w e s h
  obtain ⟨A,ha,hz⟩ := mem_iUnion₂.mp h
  obtain ⟨x,_,rfl⟩ := ha.1
  exact mem_iUnion₂.mpr ⟨_,ha,HorizontalSaturated.closure_sat (leaf_sat x) op nf e s hz⟩

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem HorizontalSaturated.component (sat : HorizontalSaturated q A) (x : X) :
    HorizontalSaturated q (connectedComponentIn A x) := by
  intro D f op nf z w e s hz
  rw [connectedComponentIn_eq hz]
  exact (leaf_preconnected q (f z)).subset_connectedComponentIn (leaf_self _ _)
    (fun _ h => h _ sat (connectedComponentIn_subset _ _ hz))
    (leaf_sat _ op nf e s (leaf_self _ _))

variable [CompactSpace X] [ConnectedSpace X] (nz : ∃ x, x ∉ q.zeroLocus)
include nz

theorem cutSet_closed : IsClosed (cutSet q) :=
  (finite_critical nz).isClosed_biUnion fun _ _ => isClosed_closure

theorem cut_frontier (x : X) :
    let Y := connectedComponentIn (cutSet q)ᶜ x
    IsOpen Y ∧ HorizontalSaturated q Y ∧ frontier Y ⊆ cutSet q ∧
    HorizontalSaturated q (frontier Y) := by
  let := ChartedSpace.locallyConnectedSpace ℂ X
  have op := (cutSet_closed nz).isOpen_compl
  have sat : HorizontalSaturated q (connectedComponentIn (cutSet q)ᶜ x) := HorizontalSaturated.component (HorizontalSaturated.compl (cutSet_sat q)) x
  refine ⟨op.connectedComponentIn,sat,?_,?_⟩
  · rintro y ⟨yc,yn⟩
    by_contra yf
    obtain ⟨z,zy,zx⟩ := mem_closure_iff_nhds.mp yc _
      (op.connectedComponentIn.mem_nhds (mem_connectedComponentIn (show y ∈ (cutSet q)ᶜ from yf)))
    apply yn
    rw [op.connectedComponentIn.interior_eq,connectedComponentIn_eq zx,← connectedComponentIn_eq zy]
    exact mem_connectedComponentIn yf
  · rw [frontier,op.connectedComponentIn.interior_eq]
    intro D f od nf z w e s h
    exact ⟨HorizontalSaturated.closure_sat sat od nf e s h.1,HorizontalSaturated.compl sat od nf e s h.2⟩

omit nz [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] in
theorem regular_part {S : Set X} (fin : S.Finite) (op : IsOpen Y) :
    closure (Y \ S) = closure Y ∧ (IsPreconnected Y → IsPreconnected (Y \ S)) := by
  constructor
  · refine subset_antisymm (closure_mono sdiff_subset)
      (closure_minimal ?_ isClosed_closure)
    intro p hp
    apply mem_closure_iff_nhds.mpr
    intro N hn
    by_contra bad
    let e := chartAt ℂ p
    have ps : p ∈ e.source := mem_chart_source _ _
    have hit : e '' S ∈ 𝓝 (e p) := by
      have ct := e.continuousAt_symm (e.map_source ps)
      have n : N ∩ Y ∈ 𝓝 (e.symm (e p)) := by rw [e.left_inv ps]; exact inter_mem hn (op.mem_nhds hp)
      filter_upwards [e.open_target.mem_nhds (e.map_source ps),ct n] with z hz h
      exact ⟨_,Classical.byContradiction fun a => bad ⟨_,h.1,h.2,a⟩,e.right_inv hz⟩
    exact infinite_of_mem_nhds _ hit (fin.image e)
  · intro con
    induction S,fin using Set.Finite.induction_on with
    | empty => simpa using con
    | @insert p S _ fs ih =>
      rw [show Y \ insert p S = (Y \ S) \ {p} by ext; simp; tauto]
      exact Thurston.Jordan.delete_chart (op.sdiff fs.isClosed) ih (chartAt ℂ p) (mem_chart_source _ _)

theorem cut_boundary_edges (x : X) :
    let Y := connectedComponentIn (cutSet q)ᶜ x
    ∃ E : Set (Set X), E.Finite ∧ (∀ A ∈ E, CriticalLeaf q A) ∧
      frontier Y = ⋃ A ∈ E, closure A := by
  let := ChartedSpace.locallyConnectedSpace ℂ X
  let Y := connectedComponentIn (cutSet q)ᶜ x
  obtain ⟨op,_,sub,sat⟩ := cut_frontier nz x
  let E := {A : Set X | CriticalLeaf q A ∧ A ⊆ frontier Y}
  let G := ⋃ A ∈ E, closure A
  have fe : E.Finite := (finite_critical nz).subset fun _ h => h.1
  have gc : IsClosed G := fe.isClosed_biUnion fun _ _ => isClosed_closure
  refine ⟨E,fe,fun _ h => h.1,subset_antisymm ?_
    (iUnion₂_subset fun A h => closure_minimal h.2 isClosed_frontier)⟩
  have regular : frontier Y \ singularSet q ⊆ G := by
    rintro p ⟨hp,pr⟩
    obtain ⟨A,ha,pc⟩ := mem_iUnion₂.mp (sub hp)
    have pa : p ∈ A := by
      by_contra bad
      exact pr (ha.2.1 ⟨pc,bad⟩)
    refine mem_iUnion₂.mpr ⟨A,⟨ha,?_⟩,pc⟩
    obtain ⟨z,_,rfl⟩ := ha.1
    rw [← leaf_eq pa]
    exact fun _ h => h _ sat hp
  intro p hp
  by_contra miss
  let N := connectedComponentIn Gᶜ p
  have no : IsOpen N := gc.isOpen_compl.connectedComponentIn
  have pn : p ∈ N := mem_connectedComponentIn miss
  have pc : p ∈ closure (Y \ singularSet q) := by
    rw [(regular_part (singularSet_finite nz) op).1]
    exact hp.1
  obtain ⟨y,yn,yy,yr⟩ := mem_closure_iff_nhds.mp pc _ (no.mem_nhds pn)
  have con := (regular_part (singularSet_finite nz) no).2 isPreconnected_connectedComponentIn
  have incl : N \ singularSet q ⊆ Y := by
    apply con.subset_of_closure_inter_subset op ⟨y,⟨yn,yr⟩,yy⟩
    rintro z ⟨zc,zn,zr⟩
    by_contra bad
    exact connectedComponentIn_subset Gᶜ p zn (regular ⟨⟨zc,fun h => bad (interior_subset h)⟩,zr⟩)
  obtain ⟨A,ha,hc⟩ := mem_iUnion₂.mp (sub hp)
  obtain ⟨z,zn,za⟩ := mem_closure_iff_nhds.mp hc _ (no.mem_nhds pn)
  obtain ⟨w,wr,ae⟩ := ha.1
  have zr : z ∉ singularSet q := disjoint_left.mp (leaf_regular wr) (ae ▸ za)
  exact connectedComponentIn_subset (cutSet q)ᶜ x (incl ⟨zn,zr⟩)
    (mem_iUnion₂.mpr ⟨A,ha,subset_closure za⟩)

/-- Hubbard §5.3, the coverage argument after (5.3.12), in the
original surface. Unattached singularities are allowed inside Y. -/
theorem BoxCover.fill_component (cover : BoxCover q J W) (cl : IsClosed J)
    (ends : (J \ interior (closure W)).Finite)
    (component : Y = connectedComponentIn (cutSet q)ᶜ x)
    (meet : (Y ∩ closure W).Nonempty)
    (nonperiodic : ∀ y ∈ Y, y ∉ singularSet q → ¬ IsCompact (horizontalLeaf q y)) :
    closure Y ⊆ closure W := by
  subst Y
  let Y := connectedComponentIn (cutSet q)ᶜ x
  have op := (cut_frontier nz x).1
  obtain ⟨dense,pre⟩ := regular_part (singularSet_finite nz) op
  have conn := pre isPreconnected_connectedComponentIn
  have hit : ((Y \ singularSet q) ∩ W).Nonempty := by
    obtain ⟨p,py,pw⟩ := meet
    obtain ⟨_,_,R,e⟩ := cover
    rw [e] at pw
    obtain ⟨y,yy,yr⟩ := mem_closure_iff_nhds.mp pw _ (op.mem_nhds py)
    have uo := isOpen_iUnion fun i => (R i).open_region
    have yc : y ∈ closure (Y \ singularSet q) := by rw [dense]; exact subset_closure yy
    obtain ⟨z,zr,zy⟩ := mem_closure_iff_nhds.mp yc _ (uo.mem_nhds yr)
    have zc : z ∈ closure W := by rw [e]; exact subset_closure zr
    exact mem_closure_iff_nhds.mp zc _ ((op.sdiff (singularSet_finite nz).isClosed).mem_nhds zy)
  rw [← dense]
  refine cover.fill_cut cl ends conn hit ?_ (fun y h => nonperiodic y h.1)
    (disjoint_left.mpr fun _ h => h.2)
  intro y h r
  rintro (ys|ya)
  · exact r ys
  obtain ⟨A,ha,ay⟩ := mem_iUnion₂.mp ya
  exact connectedComponentIn_subset (cutSet q)ᶜ x h.1
    (mem_iUnion₂.mpr ⟨A,ha,subset_closure ay⟩)

theorem BoxCover.closed_sweep_eq (cover : BoxCover q J W) (cl : IsClosed J)
    (ends : (J \ interior (closure W)).Finite)
    (component : Y = connectedComponentIn (cutSet q)ᶜ x)
    (withinY : W ⊆ Y) (hit : W.Nonempty)
    (nonperiodic : ∀ y ∈ Y, y ∉ singularSet q → ¬ IsCompact (horizontalLeaf q y)) :
    closure W = closure Y := by
  obtain ⟨p,hp⟩ := hit
  exact subset_antisymm (closure_mono withinY)
    (cover.fill_component nz cl ends component ⟨p,withinY hp,subset_closure hp⟩ nonperiodic)

end Teichmuller.Hubbard

namespace Teichmuller.Hubbard
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [CompactSpace X] [ConnectedSpace X]
    {P : Set X} {q : QuadraticDifferential P}

/-- Decomposition in X before duplicating the sides of the cuts. -/
theorem critical_decomposition (nz : ∃ x, x ∉ q.zeroLocus) :
    ∃ E : Set (Set X), ∃ pieces : Set (Set X),
      E = {A | CriticalLeaf q A} ∧ E.Finite ∧ E.PairwiseDisjoint id ∧
      pieces.PairwiseDisjoint id ∧
      (⋃ Y ∈ pieces, Y) = (⋃ A ∈ E, closure A)ᶜ ∧
      ∀ Y ∈ pieces, IsOpen Y ∧ IsConnected Y ∧ HorizontalSaturated q Y ∧
        ∃ edges ⊆ E, edges.Finite ∧ frontier Y = ⋃ A ∈ edges, closure A := by
  let F := (cutSet q)ᶜ
  refine ⟨_,connectedComponentIn F '' F,rfl,finite_critical nz,?_,?_,?_,?_⟩
  · intro A ha B hb ne
    obtain ⟨x,_,rfl⟩ := ha.1
    obtain ⟨y,_,rfl⟩ := hb.1
    exact disjoint_left.mpr fun z a b => ne ((leaf_eq a).symm.trans (leaf_eq b))
  · rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ ne
    exact disjoint_left.mpr fun z a b =>
      ne ((connectedComponentIn_eq a).trans (connectedComponentIn_eq b).symm)
  · refine subset_antisymm (iUnion₂_subset ?_) ?_
    · rintro _ ⟨x,_,rfl⟩
      exact connectedComponentIn_subset F x
    · exact fun x hx => mem_iUnion₂.mpr ⟨_,⟨x,hx,rfl⟩,mem_connectedComponentIn hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨op,sat,_⟩ := cut_frontier nz x
    obtain ⟨E,fin,h,e⟩ := cut_boundary_edges nz x
    exact ⟨op,⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩,
      sat,E,fun _ ha => h _ ha,fin,e⟩

end Teichmuller.Hubbard
