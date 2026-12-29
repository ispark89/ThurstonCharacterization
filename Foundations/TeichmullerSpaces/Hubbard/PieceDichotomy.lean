/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.PeriodicPieces

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {T : ℝ} {p : X} {D : Set ℂ} {f : ℂ → X}
  [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]

omit [SecondCountableTopology X] in
theorem singular_noncompact (nz : ∃ x, x ∉ q.zeroLocus) {Y : Set X}
    (py : Y ∈ 𝓝 p) (ps : p ∈ singularSet q) :
    ∃ x ∈ Y, x ∉ singularSet q ∧ ¬ IsCompact (horizontalLeaf q x) := by
  obtain ⟨C⟩ := coneCoordinate_of_nonzero nz p
  obtain ⟨L,r,rp,lp,lc,src,reg,inside⟩ := cone_cutoff nz C
  have nh : coneMap C '' (L ∩ Y) ∈ 𝓝 (coneMap C p) := by
    apply cone_open C C.surfaceDomain_mem
    rw [Filter.mem_map]
    exact mem_of_superset (inter_mem lp py) (subset_preimage_image _ _)
  have zero : coneMap C p = 0 := C.zero
  rw [zero] at nh
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t^C.n < r := by
    have ct : Continuous (fun t : ℝ => t^C.n) := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds (ct.continuousAt (x := 0)
      (gt_mem_nhds (by simpa [zero_pow C.pos.ne'] using rp)))
  have td : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  obtain ⟨s,sr,sp,x,⟨xl,xy⟩,eq⟩ := (small.and ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin).and (show ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ), (t:ℂ) ∈ coneMap C '' (L ∩ Y) from td nh))).exists
  have xr := reg x xl (by rintro rfl; rw [zero] at eq; exact sp.ne (by exact_mod_cast eq))
  refine ⟨x,xy,xr,?_⟩
  intro kc
  let B := horizontalLeaf q x
  have cl : IsClosed (coneMap C '' (L ∩ B)) :=
    ((lc.inter_right kc.isClosed).image_of_continuousOn
      ((cone_cont C).mono (inter_subset_left.trans src))).isClosed
  have hit : (0:ℂ) ∈ coneMap C '' (L ∩ B) := by
    apply cl.mem_of_tendsto td
    filter_upwards [small,self_mem_nhdsWithin] with t tr tp
    simpa using (ray_constant C (leaf_sat x) kc.isClosed lc src reg inside
      (u := 1) (by simp) sp (show 0 < t from tp) sr tr).mp
      ⟨x,⟨xl,leaf_self _ _⟩,by simpa using eq⟩
  obtain ⟨y,⟨yl,yb⟩,e⟩ := hit
  have yp := C.surfaceCoord_inj (src yl) C.surfaceDomain_mem (e.trans zero.symm)
  exact disjoint_left.mp (leaf_regular xr) yb (yp.symm ▸ ps)

def PeriodicRegion (q : QuadraticDifferential P) (Y : Set X) : Prop :=
  ∃ T > 0, ∀ x ∈ Y, x ∉ singularSet q ∧ x ∈ periodSet q T ∧
    IsCompact (horizontalLeaf q x) ∧
    ∃ (J : Set X) (R : ReturnBox q J), R.cylinder = true ∧
      InjOn R.f (flowBox R.T R.H) ∧ InjOn (fun y => R.f (xy 0 y)) R.base ∧
      ∃ y ∈ R.base, R.f (xy 0 y) = x

theorem piece_dichotomy (a : q.area univ = 1) {Y : Set X} (hy : Y ∈ piecesOf q) :
    PeriodicRegion q Y ∨ ∀ x ∈ Y, x ∉ singularSet q → ¬ IsCompact (horizontalLeaf q x) := by
  by_cases np : ∀ x ∈ Y, x ∉ singularSet q → ¬ IsCompact (horizontalLeaf q x)
  · exact Or.inr np
  push Not at np
  obtain ⟨x,hx,xr,kc⟩ := np
  obtain ⟨T,tp,all⟩ := periodic_piece a hy hx xr kc
  have nz := coefficient_nonzero_of_area a
  have yo : IsOpen Y := by obtain ⟨u,_,rfl⟩ := hy; exact (cut_frontier nz u).1
  left
  refine ⟨T,tp,?_⟩
  intro y hy
  have yr : y ∉ singularSet q := by
    intro h
    obtain ⟨w,wy,wr,nc⟩ := singular_noncompact nz (yo.mem_nhds hy) h
    exact nc ((compact_iff_loop a wr).mpr (all w wy wr).2)
  obtain ⟨m,loop⟩ := all y hy yr
  exact ⟨yr,m,(compact_iff_loop a yr).mpr loop,loop_collar loop⟩

theorem finite_piece_cover [MeasurableSpace X] [BorelSpace X]
    (C : StretchAtlas q h pos) [IsFiniteMeasure C.sourceArea]
    (a : q.area univ = 1) {L : ℝ} (lp : 0 < L) :
    (piecesOf q).Finite ∧ (piecesOf q).PairwiseDisjoint id ∧
    (⋃ Y ∈ piecesOf q, closure Y) = univ ∧
    ∀ Y ∈ piecesOf q, IsOpen Y ∧ IsConnected Y ∧ HorizontalSaturated q Y ∧
      (∃ E : Set (Set X), E.Finite ∧ (∀ A ∈ E, CriticalLeaf q A) ∧
        frontier Y = ⋃ A ∈ E, closure A) ∧
      (PeriodicRegion q Y ∨
        ∃ (J : Set X) (A : Set (ReturnBox q J)), A.Finite ∧ A.PairwiseDisjoint ReturnBox.region ∧
          (∀ R ∈ A, R.region ⊆ Y ∧ L < R.T ∧ InjOn R.f (flowBox R.T R.H)) ∧
          closure Y = ⋃ R ∈ A, closure R.region) := by
  have nz := coefficient_nonzero_of_area a
  refine ⟨finite_pieces nz,?_,pieces_cover nz,?_⟩
  · rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ ne
    exact disjoint_left.mpr fun z m n =>
      ne ((connectedComponentIn_eq m).trans (connectedComponentIn_eq n).symm)
  intro Y hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨yo,sat,_⟩ := cut_frontier nz x
  obtain ⟨E,fe,g,e⟩ := cut_boundary_edges nz x
  have yn : (connectedComponentIn (cutSet q)ᶜ x).Nonempty := ⟨x,mem_connectedComponentIn hx⟩
  refine ⟨yo,⟨yn,isPreconnected_connectedComponentIn⟩,sat,⟨E,fe,g,e⟩,?_⟩
  exact (piece_dichotomy a (Y := connectedComponentIn (cutSet q)ᶜ x) ⟨x,hx,rfl⟩).imp_right
    (long_rectangles C a lp rfl yn)
end Teichmuller.Hubbard
