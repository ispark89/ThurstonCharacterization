/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.BoundaryLevels

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {D : Set ℂ} {f : ℂ → X} {H : ℝ}

omit [T2Space X] in
private theorem slide {U : Set X} (uo : IsOpen U) (op : IsOpen D)
    (nf : NaturalDevelopment q D f) {z w : ℂ} {r : ℝ}
    (ball : Metric.ball z r ⊆ D)
    (level : ∀ u ∈ Metric.ball z r, f u ∈ frontier U → u.im = z.im)
    (hw : w ∈ Metric.ball z r) (im : z.im = w.im)
    (hit : f z ∈ closure U) : f w ∈ closure U := by
  have rp := (dist_nonneg.trans_lt (Metric.mem_ball.mp hw))
  have hz := Metric.mem_ball_self (x := z) rp
  let τ := fun v : ℂ => v+(w-z)
  have ct : Continuous τ := continuous_id.add continuous_const
  have tc : Tendsto τ (𝓝 z) (𝓝 w) := by
    simpa [τ] using (ct.continuousAt (x := z)).tendsto
  apply mem_closure_iff_nhds.mpr
  intro V hv
  obtain ⟨O,ov,oo,wo⟩ := mem_nhds_iff.mp hv
  let A := Metric.ball z r ∩ τ ⁻¹' Metric.ball z r ∩ (f ∘ τ) ⁻¹' O
  have ao : IsOpen A := by
    exact ContinuousOn.isOpen_inter_preimage (nf.hol.continuousOn.comp ct.continuousOn (fun _ h => ball h.2)) (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage ct)) oo
  have za : z ∈ A := ⟨⟨hz,by simpa [τ,dist_eq_norm] using hw⟩,by simpa [τ] using wo⟩
  have fr := mem_closure_iff_frequently.mp hit
  rw [← nf.map_nhds op (ball hz)] at fr
  have fr' : ∃ᶠ v in 𝓝 z, f v ∈ U := fr
  obtain ⟨v,vu,va⟩ := (fr'.and_eventually (ao.eventually_mem za)).exists
  have bo : IsOpen (A ∩ f ⁻¹' U) :=
    (show ContinuousOn f A from nf.hol.continuousOn.mono (show A ⊆ D from fun _ h => ball h.1.1)).isOpen_inter_preimage ao uo
  have no : (Complex.im '' (A ∩ f ⁻¹' U) : Set ℝ).Nonempty := ⟨_,v,⟨va,vu⟩,rfl⟩
  obtain ⟨t,⟨x,⟨xa,xu⟩,rfl⟩,ne⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds ((Complex.isOpenMap_im _ bo).mem_nhds no.choose_spec)) (show {t : ℝ | t ≠ z.im} ∈ 𝓝[≠] no.choose from by
    by_cases e : no.choose = z.im
    · rw [e]; exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds e)))
  have diff : x.im ≠ z.im := ne
  have sub := (convex_ball z r).segment_subset xa.1.1 (show τ x ∈ Metric.ball z r from xa.1.2)
  have con := (convex_segment x (τ x)).isPreconnected.image f
    (nf.hol.continuousOn.mono (sub.trans ball))
  refine ⟨f (τ x),ov xa.2,con.subset_of_closure_inter_subset uo
    ⟨_,⟨x,left_mem_segment ℝ _ _,rfl⟩,xu⟩ ?_ ⟨_,right_mem_segment ℝ _ _,rfl⟩⟩
  rintro _ ⟨hc,u,hu,rfl⟩
  by_contra bad
  have h := level u (sub hu) ⟨hc,fun h => bad (interior_subset h)⟩
  apply diff
  obtain ⟨a,b,_,_,ab,rfl⟩ := hu
  simp [τ,← im] at h
  rwa [← add_mul,ab,one_mul] at h

theorem BoxCover.saturated {W : Set X} (cover : BoxCover q J W)
    (cl : IsClosed J) (ends : (J \ interior (closure W)).Finite) :
    HorizontalSaturated q (frontier (closure W)) := by
  have reg : closure (interior (closure W)) = closure W := by
    obtain ⟨_,_,R,e⟩ := cover
    rw [e]
    exact subset_antisymm (closure_minimal interior_subset isClosed_closure)
      (closure_mono (interior_maximal subset_closure (isOpen_iUnion fun i => (R i).open_region)))
  intro D f op nf z w eq seg hit
  let B := frontier (closure W)
  have same (x : ℂ) (hx : x ∈ segment ℝ z w) : x.im = z.im := by
    obtain ⟨a,b,_,_,ab,rfl⟩ := hx
    simp [← eq]
    rw [← add_mul,ab,one_mul]
  have loc (x : ℂ) (hx : x ∈ segment ℝ z w) :
      ∀ᶠ y in 𝓝[segment ℝ z w] x, f x ∈ B ↔ f y ∈ B := by
    by_cases h : f x ∈ B
    · obtain ⟨r,rp,b⟩ := Metric.eventually_nhds_iff.mp
        ((op.eventually_mem (seg hx)).and (cover.level_of_finite_ends op nf (seg hx) cl ends))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x rp)] with y hy by'
      refine iff_of_true h ?_
      have sub : Metric.ball x r ⊆ D := fun _ hu => (b hu).1
      have e := (same x hx).trans (same y hy).symm
      rw [show B = closure (interior (closure W)) ∩ closure (closure W)ᶜ by
        rw [reg,closure_compl]; simp [B,frontier,Set.sdiff_eq]] at h ⊢
      constructor
      · apply slide isOpen_interior op nf sub _ by' e h.1
        intro u hu hh
        rw [frontier,reg,interior_interior] at hh
        exact (b hu).2 ⟨subset_closure hh.1,hh.2⟩
      · apply slide isClosed_closure.isOpen_compl op nf sub _ by' e h.2
        intro u hu hh
        rw [frontier_compl] at hh
        exact (b hu).2 hh
    · have ct := nf.hol.continuousOn.continuousAt (op.mem_nhds (seg hx))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ct (isClosed_frontier.isOpen_compl.mem_nhds h))] with y hy
      exact iff_of_false h hy
  exact ((convex_segment z w).isPreconnected.induction₂ (fun x y => f x ∈ B ↔ f y ∈ B)
    loc (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)).mp hit

def horizontalLeaf (q : QuadraticDifferential P) (p : X) : Set X :=
  {x | ∀ L : Set X, HorizontalSaturated q L → p ∈ L → x ∈ L}

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] in
theorem leaf_sat (p : X) : HorizontalSaturated q (horizontalLeaf q p) := by
  intro D f op nf z w eq seg h L sat hp
  exact sat op nf eq seg (h L sat hp)

variable {W : Set X} (cover : BoxCover q J W)
  (cl : IsClosed J) (ends : (J \ interior (closure W)).Finite)
include cover cl ends

theorem BoxCover.leaf_ends [CompactSpace X] [ConnectedSpace X]
    (nz : ∃ x, x ∉ q.zeroLocus) {p : X} (hp : p ∈ frontier (closure W)) :
    ∃ S : Set X, S.Finite ∧ S ⊆ singularSet q ∧
      closure (horizontalLeaf q p) = horizontalLeaf q p ∪ S ∧
      IsCompact (horizontalLeaf q p ∪ S) :=
  cover.compact_leaf_with_ends cl ends
    (fun _ h => h _ (cover.saturated cl ends) hp) (leaf_sat p) nz

theorem BoxCover.finite_regular_cover {K : Set X} (kc : IsCompact K)
    (bd : K ⊆ frontier (closure W)) (reg : Disjoint K (singularSet q)) :
    ∃ T : Set X, T.Finite ∧ T ⊆ K ∧ K ⊆ ⋃ p ∈ T, horizontalLeaf q p := by
  have loc (p : X) (hp : p ∈ K) : horizontalLeaf q p ∈ 𝓝[K] p := by
    have r : p ∉ singularSet q := disjoint_left.mp reg hp
    obtain ⟨U,V,φ,g,uo,vo,pu,v0,f0,g0,phiv,gu,li,ri,cφ,ng,_⟩ :=
      regular_local_development r
    obtain ⟨a,ap,b⟩ := Metric.isOpen_iff.mp vo 0 v0
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    let A := {x | x ∈ K → x ∈ horizontalLeaf q p}
    refine ⟨A,?_,fun x h => h.1 h.2⟩
    rw [← g0,← ng.map_nhds vo v0,Filter.mem_map]
    filter_upwards [cover.level_of_finite_ends vo ng v0 cl ends,
      Metric.ball_mem_nhds (0:ℂ) ap] with w hw wb
    intro wk L sat pl
    exact sat vo ng (hw (bd wk)).symm
      (((convex_ball (0:ℂ) a).segment_subset (Metric.mem_ball_self ap) wb).trans b)
      (by rwa [g0])
  refine kc.induction_on (p := fun S => ∃ T : Set X, T.Finite ∧ T ⊆ K ∧
    S ⊆ ⋃ p ∈ T, horizontalLeaf q p) ⟨∅,finite_empty,empty_subset _,empty_subset _⟩ ?_ ?_ ?_
  · rintro A B h ⟨T,ft,tk,s⟩
    exact ⟨T,ft,tk,h.trans s⟩
  · rintro A B ⟨T,ft,tk,s⟩ ⟨R,fr,rk,t⟩
    exact ⟨T ∪ R,ft.union fr,union_subset tk rk,union_subset
      (s.trans (iUnion₂_mono' fun p hp => ⟨p,Or.inl hp,Subset.rfl⟩))
      (t.trans (iUnion₂_mono' fun p hp => ⟨p,Or.inr hp,Subset.rfl⟩))⟩
  · intro p hp
    exact ⟨_,loc p hp,{p},finite_singleton _,singleton_subset_iff.mpr hp,by simp⟩


theorem BoxCover.cover_component {Y : Set X} (conn : IsPreconnected Y)
    (meet : (Y ∩ W).Nonempty)
    (acc : ∀ p ∈ Y, ∃ x ∈ closure (horizontalLeaf q p),
      x ∉ horizontalLeaf q p ∧ x ∉ singularSet q) :
    closure Y ⊆ closure W := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  apply component_in_closed_sweep conn meet
  apply disjoint_left.mpr
  intro p py hp
  obtain ⟨x,xc,xl,xr⟩ := acc p py
  have sub : horizontalLeaf q p ⊆ frontier (closure W) :=
    fun _ h => h _ (cover.saturated cl ends) hp
  exact xr (cover.leaf_accumulation cl ends sub (leaf_sat p) ⟨xc,xl⟩)

end Teichmuller.Hubbard
