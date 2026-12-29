/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.LeafIsolation

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]
  (nz : ∃ x, x ∉ q.zeroLocus)

include nz
theorem cut_level {D : Set ℂ} {f : ℂ → X} (op : IsOpen D) (nf : NaturalDevelopment q D f)
    {z : ℂ} (hz : z ∈ D) :
    ∀ᶠ w in 𝓝 z, f w ∈ cutSet q → w.im = z.im := by
  let T := {A | CriticalLeaf q A}
  let : Finite T := (finite_critical nz).to_subtype
  have ev : ∀ᶠ w in 𝓝 z, ∀ A : T, f w ∈ closure A.val → w.im = z.im := by
    apply eventually_all.mpr
    rintro ⟨A,⟨⟨x,xr,rfl⟩,ends,_⟩⟩
    by_cases h : f z ∈ closure (horizontalLeaf q x)
    · have m : f z ∈ horizontalLeaf q x := by
        by_contra bad
        exact nf.avoids_singularSet hz (ends ⟨h,bad⟩)
      have e := leaf_eq m
      have lv := isolated_leaf (nf.avoids_singularSet hz) (by rw [e]; exact ends) op nf z hz rfl
      rw [e] at lv
      filter_upwards [lv,op.mem_nhds hz] with w l wd wc
      apply l
      by_contra bad
      exact nf.avoids_singularSet wd (ends ⟨wc,bad⟩)
    · have c := nf.hol.continuousOn.continuousAt (op.mem_nhds hz)
      filter_upwards [c (isClosed_closure.isOpen_compl.mem_nhds h)] with w hw h'
      exact (hw h').elim
  filter_upwards [ev] with w hw h
  obtain ⟨A,a,c⟩ := mem_iUnion₂.mp h
  exact hw ⟨A,a⟩ c

def piecesOf (q : QuadraticDifferential P) :=
  connectedComponentIn (cutSet q)ᶜ '' (cutSet q)ᶜ

theorem incident_finite {x : X} (xr : x ∉ singularSet q) (xc : x ∈ cutSet q) :
    {Y ∈ piecesOf q | x ∈ frontier Y}.Finite := by
  obtain ⟨_,V,_,g,_,vo,_,v0,_,g0,_,_,_,_,_,ng,_⟩ := regular_local_development xr
  subst x
  obtain ⟨r,rp,b⟩ := Metric.eventually_nhds_iff.mp
    ((vo.eventually_mem v0).and (cut_level nz vo ng v0))
  let U := Metric.ball (0:ℂ) r
  have sub : U ⊆ V := fun _ h => (b h).1
  have line (z : ℂ) (h : z ∈ U) : g z ∈ cutSet q ↔ z.im = 0 := by
    constructor
    · simpa using (b h).2
    · intro e
      exact cutSet_sat q vo ng (by simp [e]) (((convex_ball _ _).segment_subset
        (Metric.mem_ball_self rp) h).trans sub) xc
  let G := (cutSet q)ᶜ
  let M := fun W : Set ℂ => {Y ∈ piecesOf q | (g '' W ∩ Y).Nonempty}
  have one (W : Set ℂ) (cv : Convex ℝ W) (wu : W ⊆ U) (off : ∀ z ∈ W, z.im ≠ 0) :
      (M W).Finite := by
    have con := cv.isPreconnected.image g (ng.hol.continuousOn.mono (wu.trans sub))
    have map : g '' W ⊆ G := by
      rintro _ ⟨z,zw,rfl⟩
      exact fun h => off _ zw ((line _ (wu zw)).mp h)
    apply Set.Subsingleton.finite
    rintro _ ⟨⟨a,_,rfl⟩,p,pp,pa⟩ _ ⟨⟨d,_,rfl⟩,s,ss,sd⟩
    rw [connectedComponentIn_eq pa,connectedComponentIn_eq sd]
    exact connectedComponentIn_eq (con.subset_connectedComponentIn pp map ss)
  have neg := one (U ∩ {z | z.im < 0})
    ((convex_ball _ _).inter (convex_halfSpace_lt Complex.imLm.isLinear 0))
    inter_subset_left (fun _ h => ne_of_lt h.2)
  have pos := one (U ∩ {z | 0 < z.im})
    ((convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0))
    inter_subset_left (fun _ h => ne_of_gt h.2)
  apply (neg.union pos).subset
  rintro Y ⟨y,h⟩
  have n : g '' U ∈ 𝓝 (g 0) := by
    rw [← ng.map_nhds vo v0]
    exact Filter.image_mem_map (Metric.ball_mem_nhds _ rp)
  obtain ⟨_,⟨z,zu,rfl⟩,zy⟩ := mem_closure_iff_nhds.mp h.1 _ n
  have ne : z.im ≠ 0 := by
    obtain ⟨a,_,rfl⟩ := y
    exact fun e => connectedComponentIn_subset G a zy ((line z zu).mpr e)
  rcases lt_or_gt_of_ne ne with l|l
  · exact Or.inl ⟨y,_,⟨z,⟨zu,l⟩,rfl⟩,zy⟩
  exact Or.inr ⟨y,_,⟨z,⟨zu,l⟩,rfl⟩,zy⟩

theorem finite_pieces : (piecesOf q).Finite := by
  let M := fun A : Set X => {Y ∈ piecesOf q | A ⊆ frontier Y}
  have one (A : Set X) (ha : CriticalLeaf q A) : (M A).Finite := by
    obtain ⟨x,xr,rfl⟩ := ha.1
    have h : x ∈ cutSet q := mem_iUnion₂.mpr ⟨_,ha,subset_closure (leaf_self _ _)⟩
    exact (incident_finite nz xr h).subset fun _ m => ⟨m.1,m.2 (leaf_self _ _)⟩
  apply (((finite_critical nz).biUnion (fun A ha => one A ha)).insert univ).subset
  intro Y hy
  by_cases u : Y = univ
  · exact Or.inl u
  right
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨E,_,all,e⟩ := cut_boundary_edges nz x
  have ne : E.Nonempty := by
    by_contra emp
    rw [not_nonempty_iff_eq_empty.mp emp] at e
    have cl := isClopen_iff_frontier_eq_empty.mpr (by simpa using e :
      frontier (connectedComponentIn (cutSet q)ᶜ x) = ∅)
    exact (show (connectedComponentIn (cutSet q)ᶜ x).Nonempty from
      ⟨x,mem_connectedComponentIn hx⟩).ne_empty ((isClopen_iff.mp cl).resolve_right u)
  obtain ⟨A,ha⟩ := ne
  refine mem_iUnion₂.mpr ⟨A,all A ha,⟨x,hx,rfl⟩,?_⟩
  rw [e]
  exact fun _ m => mem_iUnion₂.mpr ⟨A,ha,subset_closure m⟩
end Teichmuller.Hubbard
