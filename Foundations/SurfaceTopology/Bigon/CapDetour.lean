/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.Detour
public import Foundations.SurfaceTopology.Curves.ArcParameters
public import Foundations.SurfaceTopology.Bigon.CapNeighborhood
public import Foundations.SurfaceTopology.Bigon.IntervalExchange

@[expose] public section
open HyperbolicSurface.Representatives Surface.Intersection Surface.Separation Surface.Curves
/-! # Moving a bigon edge past the other curve -/
open Set Function Surface Thurston Thurston.Sphere Topology Filter
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Bigon
open Pants
variable {C D P N U V : Set Y} {f : ℝ → Y} {α β : I → Y} {p : Y}

private theorem open_arc (hf : Simple f) {a b t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ W : Set Y, IsOpen W ∧ f t ∈ W ∧ W ∩ range f ⊆ f '' Ioo a b := by
  obtain ⟨W,op,eq⟩ := isOpen_induced_iff.mp (hf.cover.isOpenMap (Ioo a b) isOpen_Ioo)
  refine ⟨W,op,?_,?_⟩
  · exact (show rangeFactorization f t ∈ Subtype.val ⁻¹' W by
      rw [eq]; exact mem_image_of_mem _ ht)
  rintro _ ⟨w,⟨s,rfl⟩⟩
  have : rangeFactorization f s ∈ Subtype.val ⁻¹' W := w
  rw [eq] at this
  obtain ⟨u,hu,e⟩ := this
  exact ⟨u,hu,congrArg Subtype.val e⟩

private theorem detour_near_edge {K : Set Y} {x y : Y}
    (cross : CrossesLocally C D) (hd : Nonempty (D ≃ₜ Circle)) (closed : IsClosed C)
    (hc : IsPreconnected K) (kd : K ⊆ D) (op : IsOpen N) (kn : K ⊆ N)
    (xk : x ∈ K) (yk : y ∈ K) (xc : x ∈ C) (yc : y ∈ C)
    (only : K ∩ C ⊆ {x,y}) (hp : p ∈ Dᶜ)
    {L R : Set Y} (ol : IsOpen L) (or' : IsOpen R) (dis : Disjoint L R)
    (xl : x ∈ L) (yr : y ∈ R) :
    ∃ β : I → Y, Continuous β ∧ Injective β ∧ β 0 ∈ C ∩ L ∧ β 1 ∈ C ∩ R ∧
      range β ⊆ N ∩ side D p ∧ ∀ t : I, 0 < t.val → t.val < 1 → β t ∉ C := by
  let A := N ∩ (Cᶜ ∪ (L ∪ R))
  have oa : IsOpen A := op.inter (closed.isOpen_compl.union (ol.union or'))
  have ka : K ⊆ A := by
    intro z hz
    refine ⟨kn hz,?_⟩
    by_cases h : z ∈ C
    · exact Or.inr ((pair_subset_iff.mpr ⟨Or.inl xl,Or.inr yr⟩) (only ⟨hz,h⟩))
    · exact Or.inl h
  obtain ⟨W,ow,kw,_,join⟩ := side_detour hd hp hc kd oa ka
  have near {x} (xm : x ∈ K) (cx : x ∈ C) : x ∈ closure (C ∩ side D p) :=
    cross.approach ⟨cx,kd xm⟩ (circle_subset_closure_side hd hp (kd xm))
  obtain ⟨u,⟨uw,ul⟩,uc,up⟩ := mem_closure_iff.mp (near xk xc) _ (ow.inter ol) ⟨kw xk,xl⟩
  obtain ⟨v,⟨vw,vr⟩,vc,vp⟩ := mem_closure_iff.mp (near yk yc) _ (ow.inter or') ⟨kw yk,yr⟩
  obtain ⟨γ,cg,ig,g0,g1,sub⟩ := join u ⟨uw,up⟩ v ⟨vw,vp⟩
    (fun e => disjoint_left.mp dis ul (e.symm ▸ vr))
  obtain ⟨β,cb,ib,l,r,b,mid⟩ := trim_detour cg ig closed ol or' dis
    (g0.symm ▸ ⟨uc,ul⟩) (g1.symm ▸ ⟨vc,vr⟩)
    (fun z h => (sub h.1).1.2.resolve_left (fun m => m h.2))
  exact ⟨β,cb,ib,l,r,fun z hz => ⟨(sub (b hz)).1.1,(sub (b hz)).2⟩,mid⟩


/-- An empty unmarked cap in a transverse pair can be removed by a
relative ambient isotopy, with no rectangular-chart assumption. -/
theorem empty_cap_decrease (fin : P.Finite) (hf : Simple f) (ec : EssentialCurve P (range f))
    (hd : Nonempty (D ≃ₜ Circle)) (cross : CrossesLocally (range f) D)
    (many : 2 < (range f ∩ D).ncard) (_hp : p ∈ Dᶜ)
    (ca : Continuous α) (ia : Injective α) (sub : range α ⊆ range f)
    (a0 : α 0 ∈ D) (a1 : α 1 ∈ D)
    (inside : ∀ t : I, t ≠ 0 → t ≠ 1 → α t ∈ side D p)
    (cut : SphereCut D p (range α) U V) (av : Disjoint (closure U) P)
    (empty : closure U ∩ range f = range α) :
    ∃ E, CurveIsotopic P (range f) E ∧ CrossesLocally E D ∧ E ∩ D ⊂ range f ∩ D := by
  have edge : range α ⊆ frontier U := cut.seam.symm.subset.trans inter_subset_left
  have bd : range α ∩ D ⊆ {α 0,α 1} := by
    rintro _ ⟨⟨t,rfl⟩,ad⟩
    by_cases l : t = 0
    · simp [l]
    by_cases r : t = 1
    · simp [r]
    exact (side_sub _ _ (inside t l r) ad).elim
  have out : ¬ range f ⊆ closure U := by
    intro h
    have inc : range f ∩ D ⊆ {α 0,α 1} :=
      fun z hz => bd ⟨empty.subset ⟨h hz.1,hz.1⟩,hz.2⟩
    exact many.not_ge ((ncard_le_ncard inc ((finite_singleton _).insert _)).trans
      (ncard_pair (ia.ne zero_ne_one)).le)
  obtain ⟨k,hk,kout⟩ := not_subset.mp out
  obtain ⟨N,op,small,con,kn,clear⟩ := cut.neighborhood fin.isClosed av kout
  obtain ⟨a,b,ab,ba,ran,ends,_,_⟩ := hf.arc_parameters ca ia sub
  have ne : f a ≠ f b := by
    intro e
    have card := ncard_pair (ia.ne zero_ne_one)
    rw [← ends,e] at card
    simp at card
  obtain ⟨kc,ke⟩ := jordan_arc_complement cut.circle_left ca ia edge
  let K := closure (frontier U \ range α)
  have kd : K ⊆ D := closure_minimal
    (fun z hz => (cut.edges.subset (Or.inl hz.1)).resolve_right hz.2) (closed_of_circle hd)
  have kf : K ⊆ frontier U := closure_minimal sdiff_subset isClosed_frontier
  have kb : {f a,f b} ⊆ K := by
    rw [ends]
    unfold K
    rw [ke]
    intro z hz
    exact ⟨edge ((pair_subset_iff.mpr ⟨mem_range_self _,mem_range_self _⟩) hz),fun h => h.2 hz⟩
  have only : K ∩ range f ⊆ {f a,f b} := by
    rw [ends]
    exact fun z hz => bd ⟨empty.subset ⟨(kf hz.1).1,hz.2⟩,kd hz.1⟩
  obtain ⟨q,hq,other⟩ : ∃ q ∈ Dᶜ, q ∉ side D p := by
    obtain ⟨x,hx,y,hy,h⟩ := separation_of_sphere (Homeomorph.refl _) ∅ D hd (disjoint_empty _)
    by_contra! no
    apply h
    change y ∈ side D x
    rw [← same (no x hx) (mem_connectedComponentIn hx)]
    exact no y hy
  have inN : f '' Icc a b ⊆ N :=
    ran.subset.trans (edge.trans (frontier_subset_closure.trans small))
  have fa := inN (mem_image_of_mem f (left_mem_Icc.mpr ab.le))
  have fb := inN (mem_image_of_mem f (right_mem_Icc.mpr ab.le))
  obtain ⟨r,pr,left⟩ := Metric.mem_nhds_iff.mp (hf.cont.continuousAt.preimage_mem_nhds
    (op.mem_nhds fa))
  obtain ⟨s,ps,right⟩ := Metric.mem_nhds_iff.mp (hf.cont.continuousAt.preimage_mem_nhds
    (op.mem_nhds fb))
  let d := min r (min s ((a+1-b)/3))
  have pos : 0 < d := lt_min pr (lt_min ps (by linarith))
  have dr : d ≤ r := min_le_left _ _
  have ds : d ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have dn : d ≤ (a+1-b)/3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨L,oL,al,Ls⟩ := open_arc hf (show a ∈ Ioo (a-d) b from ⟨by linarith,ab⟩)
  obtain ⟨R,oR,br,Rs⟩ := open_arc hf (show b ∈ Ioo a (b+d) from ⟨ab,by linarith⟩)
  obtain ⟨L',R',ol,or',xl,yr,sep⟩ := t2_separation ne
  obtain ⟨β,cb,ib,l,r',be,mid⟩ := detour_near_edge cross hd (closed_of_circle hf.circle)
    kc.closure kd op (kf.trans (frontier_subset_closure.trans small))
    (pair_subset_iff.mp kb).1 (pair_subset_iff.mp kb).2 (mem_range_self _) (mem_range_self _)
    only hq (oL.inter ol) (oR.inter or') (sep.mono inter_subset_right inter_subset_right)
    ⟨al,xl⟩ ⟨br,yr⟩
  have off : Disjoint (range β) (f '' Icc a b) := by
    rw [ran]
    refine disjoint_left.mpr ?_
    rintro _ m ⟨u,rfl⟩
    have y := (be m).2
    have u0 : u ≠ 0 := fun h => side_sub _ _ y (h.symm ▸ a0)
    have u1 : u ≠ 1 := fun h => side_sub _ _ y (h.symm ▸ a1)
    exact other (by rw [← same y (inside u u0 u1)]; exact mem_connectedComponentIn hq)
  obtain ⟨u,hu,eu⟩ := Ls ⟨l.2.1,l.1⟩
  obtain ⟨v,hv,ev⟩ := Rs ⟨r'.2.1,r'.1⟩
  have ua : u < a := by
    by_contra! h
    exact disjoint_left.mp off (mem_range_self 0) ⟨u,⟨h,hu.2.le⟩,eu⟩
  have bv : b < v := by
    by_contra! h
    exact disjoint_left.mp off (mem_range_self 1) ⟨v,⟨hv.1.le,h⟩,ev⟩
  have vv : v < u+1 := by linarith [hu.1,hv.2]
  have sm : f '' Ioo u v ⊆ N := by
    rintro _ ⟨x,hx,rfl⟩
    rcases lt_or_ge x a with h|h
    · apply left
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hu.1,hx.1]
    rcases le_or_gt x b with h'|h'
    · exact inN ⟨x,⟨h,h'⟩,rfl⟩
    · apply right
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hv.2,hx.2]
  exact exchange_interval fin hf ec cross cb ib eu.symm ev.symm mid (ua.trans hv.1) vv
    (disjoint_left.mpr fun z hz => side_sub _ _ (be hz).2)
    ⟨f a,⟨a,⟨ua,hv.1⟩,rfl⟩,kd (pair_subset_iff.mp kb).1⟩ con
    (union_subset sm (be.trans inter_subset_left)) (fun h => kn (h hk)) clear

end Surface.Bigon
end
