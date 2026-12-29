/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinClosed
public import Foundations.SurfaceTopology.Epstein.EpsteinExhaust
public import Foundations.SurfaceTopology.Epstein.EpsteinCountableCover

@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Bigon Surface.Covering Surface.Disk
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {E S : Type} [TopologicalSpace E] [TopologicalSpace S]

/-- A self-map of the closed unit disk has a fixed point. Extend the
map to the plane by radial projection and use the displacement lemma. -/
theorem closed_disk_fixed {F : UnitDisk → UnitDisk} (c : Continuous F) :
    ∃ z : UnitDisk, F z = z := by
  let m (z : ℂ) := max 1 ‖z‖
  have pos (z : ℂ) : 0 < m z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let r : ℂ → UnitDisk := fun z => ⟨z / (m z : ℂ), by
    rw [mem_closedBall_zero_iff,norm_div,Complex.norm_of_nonneg (pos z).le]
    exact (div_le_one (pos z)).mpr (le_max_right _ _)⟩
  have cr : Continuous r := by
    have cm : Continuous m := continuous_const.max continuous_norm
    exact (continuous_id.div (Complex.continuous_ofReal.comp cm)
      (fun z => Complex.ofReal_ne_zero.mpr (pos z).ne')).subtype_mk _
  obtain ⟨x,hx⟩ := round_fixed_into_disk
    (continuous_subtypeVal.comp (c.comp cr)) (fun z _ => (F (r z)).property)
  change (F (r x)).val = x at hx
  have le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hx ▸ (F (r x)).property)
  refine ⟨r x,Subtype.ext ?_⟩
  change (F (r x)).val = x / (m x : ℂ)
  rw [hx,show m x = 1 from max_eq_left le,Complex.ofReal_one,div_one]

theorem fixed_on_disk {A : Set E} (e : UnitDisk ≃ₜ A) {d : E ≃ₜ E}
    (sub : MapsTo d A A) : ∃ z, d z = z := by
  let f : A → A := fun x => ⟨d x,sub x.property⟩
  have cf : Continuous f := (d.continuous.comp continuous_subtypeVal).subtype_mk _
  obtain ⟨z,h⟩ := closed_disk_fixed (e.symm.continuous.comp (cf.comp e.continuous))
  have eq : f (e z) = e z := e.symm_apply_eq.mp h
  exact ⟨e z,congrArg Subtype.val eq⟩

variable [T2Space E] [ChartedSpace Plane E] [SimplyConnectedSpace E]

/-- A deck transformation preserving a lifted Jordan curve and a
connected parallel trace must preserve one of the disks it bounds. -/
theorem fixed_parallel [CompactSpace E] {C K : Set E} (j : Jordan C)
    (k : IsConnected K) (dis : Disjoint C K) {d : E ≃ₜ E}
    (ec : d '' C = C) (sk : MapsTo d K K) : ∃ x, d x = x := by
  obtain ⟨A,B,s,a,b⟩ := regular_simply C j Subset.rfl
  have aux {U V : Set E} (v : Split C U V) (r : Region U) (ku : K ⊆ U) :
      ∃ x, d x = x := by
    have sub : d '' U ⊆ U ∪ V := by
      rw [v.cover,← ec]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      exact v.off hx (d.injective e ▸ hy)
    obtain ⟨z,hz⟩ := k.nonempty
    have m := (r.con.isPreconnected.image d d.continuous.continuousOn).subset_left_of_subset_union
      v.oa v.ob v.dis sub ⟨d z,mem_image_of_mem _ (ku hz),ku (sk hz)⟩
    apply fixed_on_disk (r.disk (regular_simply _) isClosed_closure.isCompact).some
    exact image_subset_iff.mp ((d.image_closure U).subset.trans (closure_mono m))
  rcases choose_side k.isPreconnected s.oa s.ob s.dis
      (by rw [s.cover]; exact fun _ h l => disjoint_left.mp dis l h) with t|t
  · exact aux s (s.region a b j) t
  exact aux s.symm (s.symm.region b a j) t

variable [T2Space S] {p : E → S} {g : ℝ → S}

omit [T2Space E] [ChartedSpace Plane E] [SimplyConnectedSpace E] in
theorem parallel_move (hg : Simple g) (bg : Bicollar (range g)) :
    ∃ u : ℝ → S, Continuous u ∧ Periodic u 1 ∧ Move ∅ u g ∧ Disjoint (range g) (range u) := by
  obtain ⟨b,ib,r⟩ := bg
  let f := fun z : Circle => b (z,0)
  have cf : Continuous f := b.continuous.comp (continuous_id.prodMk continuous_const)
  have inj : Injective f := fun _ _ e => (Prod.mk.inj (ib e)).1
  let e := (cf.isClosedEmbedding inj).isEmbedding.toHomeomorph
  have m (t : ℝ) : g t ∈ range f := r.symm.subset (mem_range_self t)
  let a (t : ℝ) := e.symm ⟨g t,m t⟩
  have ca : Continuous a := e.symm.continuous.comp (hg.cont.subtype_mk m)
  have per : Periodic a 1 := fun t => congrArg e.symm (Subtype.ext (hg.period t))
  let u (t : ℝ) := b (a t,1)
  let H : C(I × I,S) := ⟨fun z => b (a z.2,1-z.1.val),
    b.continuous.comp ((ca.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
      (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)))⟩
  refine ⟨u,b.continuous.comp (ca.prodMk continuous_const),?_,⟨H,fun _ h => h,?_,?_,?_⟩,?_⟩
  · intro t; unfold u; rw [per t]
  · intro t
    change b (a 0,1-t.val) = b (a 1,1-t.val)
    rw [show a 1 = a 0 by simpa using per 0]

  · intro t; change b (a t,1-(0:ℝ)) = _; rw [sub_zero]
  · intro t
    change b (a t,1-(1:ℝ)) = g t
    rw [sub_self]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨g t,m t⟩)
  rw [← r]
  refine disjoint_left.mpr ?_
  rintro _ ⟨z,rfl⟩ ⟨t,h⟩
  exact one_ne_zero (Prod.mk.inj (ib h)).2

/-- A compact universal cover rules out an essential two-sided circle. -/
theorem disk_of_compact_cover [CompactSpace E] (cov : IsCoveringMap p)
    (onto : Surjective p) (hg : Simple g) (bg : Bicollar (range g)) : BoundsDisk (range g) := by
  let := ChartedSpace.locallyPathConnectedSpace Plane E
  obtain ⟨a,ha⟩ := onto (g 0)
  obtain ⟨v,⟨_,hv⟩,_⟩ := cov.existsUnique_continuousMap_lifts ⟨g,hg.cont⟩ 0 a ha
  have pr (t) : p (v t) = g t := congrFun hv t
  have bad : ¬ Injective v := by
    intro inj
    have emb := hg.lift_closed_embedding cov v.continuous pr inj
    have h : IsCompact (v '' univ) := (emb.isClosedMap _ isClosed_univ).isCompact
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ))
      (isCompact_univ_iff.mp (emb.isEmbedding.isCompact_iff.mpr h))
  have j := periodic_lift_circle cov hg v.continuous pr bad
  obtain ⟨d,over,step⟩ := periodic_lift_deck cov hg.period v.continuous pr
  obtain ⟨u,cu,pu,m,dis⟩ := parallel_move hg bg
  obtain ⟨w,_,q,l⟩ := m.common_deck cov cu pu v.continuous pr d over step

  have ec : d '' range v = range v := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩; exact ⟨t+1,(step t).symm⟩
    rintro _ ⟨t,rfl⟩
    exact ⟨v (t-1),mem_range_self _,by rw [step,sub_add_cancel]⟩
  have dw : Disjoint (range v) (range w) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨s,rfl⟩ ⟨t,eq⟩
    exact disjoint_left.mp dis (mem_range_self s) ⟨t,(q t).symm.trans ((congrArg p eq).trans (pr s))⟩
  obtain ⟨x,fix⟩ := fixed_parallel j (isConnected_range w.continuous) dw ec
    (by rintro _ ⟨t,rfl⟩; exact ⟨t+1,(l t).symm⟩)
  have per : Periodic v 1 := fun t => (step t).symm.trans (deck_eq_id_of_fixed cov d over fix _)
  have sv : Simple v := ⟨v.continuous,per,fun s t e =>
    hg.inj s t ((pr s).symm.trans ((congrArg p e).trans (pr t)))⟩
  have edge : InjOn p (range v) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    obtain ⟨n,hn⟩ := hg.inj s t ((pr s).symm.trans (e.trans (pr t)))
    rw [hn]; simpa using per.zsmul n t
  have h := descend_disk cov sv edge (jordan_disk sv.circle)
  rwa [← range_comp,show p ∘ v = g from funext pr] at h

section
variable [ChartedSpace Plane S] [ConnectedSpace S] [SecondCountableTopology S]

/-- A two-sided essential curve forces the universal cover to be noncompact. -/
theorem planar_cover_of_essential (hg : Simple g) (bg : Bicollar (range g))
    (n : ¬ BoundsDisk (range g)) :
    ∃ π : ℂ → S, IsCoveringMap π ∧ Surjective π := by
  obtain ⟨T,t,h,c,a,s,q,cov,onto⟩ := exists_countable_universal S
  have : NoncompactSpace T := not_compactSpace_iff.mp
    (fun k => n (disk_of_compact_cover cov onto hg bg))
  obtain ⟨e⟩ := noncompact_plane T
  exact ⟨_,cov.comp_homeomorph e.symm,onto.comp e.symm.surjective⟩

theorem transverse_surface [OrientedSurface S] {f : ℝ → S}
    (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (bf : Bicollar (range f)) (bg : Bicollar (range g))
    (cross : CrossesLocally (range f) (range g)) (n : ¬ BoundsDisk (range g)) :
    CurveIsotopic ∅ (range f) (range g) := by
  obtain ⟨π,cov,onto⟩ := planar_cover_of_essential hg bg n
  exact transverse_after_capping cov onto hf hg free bf bg cross n
end

end Surface.Epstein
end

