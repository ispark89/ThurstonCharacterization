/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.PlanarInnermost
public import Foundations.SurfaceTopology.Covering.FreeHomotopyReturn
public import Foundations.SurfaceTopology.Annulus.AnnulusCells
public import Foundations.SurfaceTopology.Bigon.SurfaceBaerReduction

@[expose] public section
open HyperbolicSurface.Representatives Surface.Covering Surface.Disk Surface.Separation Surface.Curves
/-! # From a bounded crosscut to a global empty bigon on a planar cover -/
open Set Function Topology Filter Surface Thurston Thurston.Sphere
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Bigon
open Pants

variable {S : Type} [TopologicalSpace S] [T2Space S] {π : ℂ → S} {f g : ℝ → S}

/-- The full preimage of the first curve crosses a compactified
reference lift locally at every finite crossing. -/
theorem compactified_lift_cross (cov : IsCoveringMap π) (hg : Simple g)
    (cross : CrossesLocally (range f) (range g))
    {v : ℝ → ℂ} (cv : Continuous v) (pv : ∀ t, π (v t) = g t) :
    CrossesLocally (OnePoint.some '' (π ⁻¹' range f) : Set Y) (range (OnePoint.map v)) := by
  rintro z ⟨⟨x,xf,rfl⟩,xv⟩
  obtain ⟨r,hr⟩ := finite_line_mem'.mp xv
  have xg : π x ∈ range g := ⟨r,(pv r).symm.trans (congrArg π hr)⟩
  obtain ⟨e,xe,pe⟩ := cov.isLocalHomeomorph x
  obtain ⟨d,xd,center,fc,fd⟩ := cross (π x) ⟨xf,xg⟩
  obtain ⟨W,wo,xw,step⟩ := hg.lift_local_interval_uniform cov
    (show π x = g r by rw [← hr,pv]) isOpen_univ (mem_univ _)
  have local' : ∀ᶠ y in 𝓝 x, y ∈ range v ↔ π y ∈ range g := by
    filter_upwards [wo.mem_nhds xw] with y hy
    constructor
    · rintro ⟨s,rfl⟩; exact ⟨s,(pv s).symm⟩
    · rintro ⟨s,hs⟩
      obtain ⟨l,⟨ly,lp⟩,_⟩ := cov.existsUnique_continuousMap_lifts (⟨g,hg.cont⟩ : C(ℝ,S)) s y hs.symm
      obtain ⟨_,_,n,_,nx⟩ := step l l.continuous (congrFun lp) s (ly.symm ▸ hy)
      rcases hg.lift_ranges_equal_or_disjoint cov cv l.continuous pv (congrFun lp)
        with eq|dis
      · exact eq.symm ▸ ⟨s,ly⟩
      · exact (disjoint_left.mp dis ⟨r,hr⟩ ⟨r+n,nx⟩).elim
  let E := OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph (OnePoint.some : ℂ → Y)
  have xE : (x:Y) ∈ E.target := by simp [E]
  have inv : E.symm (x:Y) = x := OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv
  let F := E.symm.trans (e.trans d)
  have fsrc : (x:Y) ∈ F.source := by
    change (x:Y) ∈ E.symm.source ∧ E.symm (x:Y) ∈ (e.trans d).source
    exact ⟨xE,by rw [inv]; exact ⟨xe,pe ▸ xd⟩⟩
  have loc (y : Y) (hy : y ∈ E.target) : ((E.symm y : ℂ) : Y) = y := by
    exact E.right_inv hy
  have ce : ContinuousAt (E.symm : Y → ℂ) (x:Y) := E.continuousAt_symm xE
  have ce' : ∀ᶠ y in 𝓝 (x:Y), E.symm y ∈ range v ↔ π (E.symm y) ∈ range g :=
    ce.eventually (inv.symm ▸ local')
  have cp : ContinuousAt (fun y : Y => π (E.symm y)) (x:Y) := cov.continuous.continuousAt.comp ce
  have fce : ∀ᶠ y in 𝓝 (x:Y), π (E.symm y) ∈ range f ↔ (d (π (E.symm y))).2 = 0 :=
    cp.eventually (by simpa only [inv] using fc)
  have fde : ∀ᶠ y in 𝓝 (x:Y), π (E.symm y) ∈ range g ↔ (d (π (E.symm y))).1 = 0 :=
    cp.eventually (by simpa only [inv] using fd)
  refine ⟨F,fsrc,?_,?_,?_⟩
  · change d (e (E.symm (x:Y))) = _
    rw [inv,← pe,center]
  · filter_upwards [E.open_target.mem_nhds xE,
      fce] with y hy he
    change (y ∈ OnePoint.some '' (π ⁻¹' range f)) ↔ (d (e (E.symm y))).2 = 0
    rw [← pe,← he]
    constructor
    · rintro ⟨z,hz,eq⟩
      exact (OnePoint.coe_injective (eq.trans (loc y hy).symm)) ▸ hz
    · intro hz
      exact ⟨E.symm y,hz,loc y hy⟩
  · filter_upwards [E.open_target.mem_nhds xE,ce',
      fde] with y hy he hd
    change (y ∈ range (OnePoint.map v)) ↔ (d (e (E.symm y))).1 = 0
    rw [← pe,← hd,← he]
    constructor
    · intro h
      exact finite_line_mem'.mp (show ((E.symm y : ℂ):Y) ∈ range (OnePoint.map v) from (loc y hy).symm ▸ h)
    · intro h
      exact (loc y hy) ▸ finite_line_mem'.mpr h


/-- A proper line and a returning arc cut off a cap not containing the
point at infinity even in its closure. -/
theorem bounded_return_cut {v u : ℝ → ℂ} (hv : IsClosedEmbedding v)
    (cu : Continuous u) (iu : Injective u) {a b : ℝ} (ab : a < b)
    (ad : u a ∈ range v) (bd : u b ∈ range v)
    (gap : ∀ r ∈ Ioo a b, u r ∉ range v) :
    ∃ (p : Y) (U V : Set Y), p ∈ (range (OnePoint.map v))ᶜ ∧
      SphereCut (range (OnePoint.map v)) p (range (planarLineArc u a b)) U V ∧
      (∞:Y) ∉ closure U := by
  let D := range (OnePoint.map v)
  let α := planarLineArc u a b
  have ca := planarLineArc_cont cu a b
  have ia := planarLineArc_inj iu ab
  let p := α ⟨1/2,by norm_num,by norm_num⟩
  have inside (z : I) (z0 : 0 < z.val) (z1 : z.val < 1) : α z ∈ Dᶜ := by
    intro e
    refine gap _ ?_ (finite_line_mem'.mp e)
    exact ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ab) z0),
      by linarith [mul_lt_of_lt_one_right (sub_pos.mpr ab) z1]⟩
  have hp : p ∈ Dᶜ := inside _ (by norm_num) (by norm_num)
  have P : p ∈ α '' Ioo (0:I) 1 := ⟨_,⟨by change (0:ℝ) < 1/2; norm_num,by change (1/2:ℝ) < 1; norm_num⟩,rfl⟩
  have safe : α '' Ioo (0:I) 1 ⊆ Dᶜ := by rintro _ ⟨z,hz,rfl⟩; exact inside z hz.1 hz.2
  have comp := (isPreconnected_Ioo.image α ca.continuousOn).subset_connectedComponentIn P safe
  obtain ⟨U,V,k⟩ := sphere_crosscut (proper_line_jordan hv) hp ca ia
    (by change planarLineArc u a b 0 ∈ D; rw [planarLineArc_zero]; exact finite_line_mem'.mpr ad)
    (by change planarLineArc u a b 1 ∈ D; rw [planarLineArc_one]; exact finite_line_mem'.mpr bd)
    (fun z h j => comp ⟨z,⟨h,j⟩,rfl⟩)
  have choose : ∃ A B, SphereCut D p (range α) A B ∧ (∞:Y) ∉ frontier A := by
    by_cases h : (∞:Y) ∈ frontier U
    · refine ⟨V,U,k.swap,fun j => ?_⟩
      obtain ⟨z,hz⟩ := k.seam.subset ⟨h,j⟩
      exact OnePoint.coe_ne_infty _ hz
    · exact ⟨U,V,k,h⟩
  obtain ⟨A,B,k',inf⟩ := choose
  refine ⟨p,A,B,hp,k',?_⟩
  rw [closure_eq_self_union_frontier]
  rintro (h|h)
  · exact side_sub _ _ (k'.cover.subset (Or.inl h)).1 ⟨∞,rfl⟩
  · exact inf h

/-- A bounded cap cut off by an arc which misses every reference lift
in its interior cannot contain any other reference lift. Its closure
meets the full reference preimage only on the chosen reference line. -/
theorem bounded_cut_reference_clear (cov : IsCoveringMap π) (hg : Simple g)
    (inj : ∀ w : ℝ → ℂ, Continuous w → (∀ t, π (w t) = g t) → Injective w)
    {v u : ℝ → ℂ} (cv : Continuous v) (pv : ∀ t, π (v t) = g t)
    {a b : ℝ} (ab : a < b) (ad : u a ∈ range v) (bd : u b ∈ range v)
    (gap : ∀ r ∈ Ioo a b, π (u r) ∉ range g)
    {p : Y} {U V : Set Y}
    (cut : SphereCut (range (OnePoint.map v)) p (range (planarLineArc u a b)) U V)
    (compact : (∞:Y) ∉ closure U) :
    Disjoint (OnePoint.some ⁻¹' U : Set ℂ) (π ⁻¹' range g) ∧
      (OnePoint.some ⁻¹' closure U : Set ℂ) ∩ (π ⁻¹' range g) ⊆ range v := by
  have boundary (x : ℂ) (hx : (x:Y) ∈ frontier U) (xg : π x ∈ range g) : x ∈ range v := by
    rcases cut.edges.subset (Or.inl hx) with h|h
    · exact finite_line_mem'.mp h
    · rw [planarLineArc_range ab] at h
      obtain ⟨_,⟨r,hr,rfl⟩,eq⟩ := h
      have eq' := OnePoint.coe_injective eq
      subst x
      rcases hr.1.eq_or_lt with h|h
      · exact h ▸ ad
      rcases hr.2.eq_or_lt with j|j
      · exact j.symm ▸ bd
      exact (gap r ⟨h,j⟩ xg).elim
  have clear : Disjoint (OnePoint.some ⁻¹' U : Set ℂ) (π ⁻¹' range g) := by
    apply disjoint_left.mpr
    intro x xu xg
    obtain ⟨r,hr⟩ := xg
    obtain ⟨w,⟨wx,wp⟩,_⟩ := cov.existsUnique_continuousMap_lifts (⟨g,hg.cont⟩ : C(ℝ,S)) r x hr.symm
    have pw (t : ℝ) : π (w t) = g t := congrFun wp t
    have wU : w r ∈ OnePoint.some ⁻¹' U := wx.symm ▸ xu
    have cp : IsCompact (closure (OnePoint.some ⁻¹' U : Set ℂ)) := by
      rw [← OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe]
      exact compact_preimage_closure compact
    obtain ⟨s,t,_,_,hs,_,_⟩ := proper_line_excursion (hg.lift_closed_embedding cov w.continuous pw (inj w w.continuous pw))
      (cut.open_left.preimage OnePoint.continuous_coe) cp wU
    rw [coe_frontier_preimage] at hs
    have hit := boundary (w s) hs ⟨s,(pw s).symm⟩
    have eq := (hg.lift_ranges_equal_or_disjoint cov cv w.continuous pv pw).resolve_right
      (fun h => disjoint_left.mp h hit (mem_range_self s))
    have xhit : x ∈ range v := by rw [eq]; exact ⟨r,wx⟩
    exact side_sub _ _ (cut.cover.subset (Or.inl xu)).1 (finite_line_mem'.mpr xhit)
  refine ⟨clear,?_⟩
  rintro x ⟨hx,xg⟩
  apply boundary x ⟨hx,?_⟩ xg
  exact fun h => disjoint_left.mp clear (show (x:Y) ∈ U from interior_subset h) xg


/-- The innermost compact cap with no other reference traces gives an
ordinary embedded bigon in the plane. Its vertices project distinctly
if there are at least two different projected crossings. -/
theorem bounded_empty_cap_bigonic (cov : IsCoveringMap π) (hf : Simple f) (hg : Simple g)
    (cross : CrossesLocally (range f) (range g)) (two : (range f ∩ range g).Nontrivial)
    {v w : ℝ → ℂ} (hv : IsClosedEmbedding v) (pv : ∀ t, π (v t) = g t)
    (cw : Continuous w) (iw : Injective w) (pw : ∀ t, π (w t) = f t)
    {s t : ℝ} (st : s < t) (sd : w s ∈ range v) (td : w t ∈ range v)
    (gap : ∀ r ∈ Ioo s t, w r ∉ range v) {p : Y}
    (hp : p ∈ (range (OnePoint.map v))ᶜ) {A B : Set Y}
    (cut : SphereCut (range (OnePoint.map v)) p (range (planarLineArc w s t)) A B)
    (compact : (∞:Y) ∉ closure A)
    (empty : Disjoint (OnePoint.some ⁻¹' A : Set ℂ) (π ⁻¹' range f))
    (ref : (OnePoint.some ⁻¹' closure A : Set ℂ) ∩ (π ⁻¹' range g) ⊆ range v) :
    ∃ E : EmbeddedBigon (∅ : Set ℂ) (π ⁻¹' range f) (π ⁻¹' range g), π E.x ≠ π E.y := by
  let D := range (OnePoint.map v)
  let C := OnePoint.some '' (π ⁻¹' range f)
  let α := planarLineArc w s t
  have ca := planarLineArc_cont cw s t
  have ia := planarLineArc_inj iw st
  have hd := proper_line_jordan hv
  have ac : range α ⊆ C := by
    rintro _ ⟨z,rfl⟩
    exact ⟨_,⟨_,(pw _).symm⟩,rfl⟩
  have clear : Disjoint A C := by
    apply disjoint_left.mpr
    rintro _ h ⟨x,hx,rfl⟩
    exact disjoint_left.mp empty h hx
  have first := cut.empty_frontier hd hp (compactified_lift_cross cov hg cross hv.continuous pv) ca ac clear
  have x : α 0 = (w s : Y) := planarLineArc_zero _ _ _
  have y : α 1 = (w t : Y) := planarLineArc_one _ _ _
  have xD : (w s:Y) ∈ D := finite_line_mem'.mpr sd
  have yD : (w t:Y) ∈ D := finite_line_mem'.mpr td
  have ends : range α ∩ D = ({(w s:Y),(w t:Y)} : Set Y) := by
    refine Subset.antisymm ?_ (pair_subset_iff.mpr ⟨⟨⟨0,x⟩,xD⟩,⟨⟨1,y⟩,yD⟩⟩)
    rintro _ ⟨⟨z,rfl⟩,zd⟩
    rcases z.property.1.eq_or_lt with h|h
    · exact Or.inl ((congrArg α (Subtype.ext h.symm)).trans x)
    rcases z.property.2.eq_or_lt with j|j
    · exact Or.inr ((congrArg α (Subtype.ext j)).trans y)
    exact (gap _ ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr st) h),
      by linarith [mul_lt_of_lt_one_right (sub_pos.mpr st) j]⟩ (finite_line_mem'.mp zd)).elim
  have ne : (w s:Y) ≠ (w t:Y) := fun h => st.ne (iw (OnePoint.coe_injective h))
  obtain ⟨l,r,il,ir,lr,edge,_⟩ := cut.choose_edges hd ca ia ends ne
  have lD : range l ⊆ D := subset_union_left.trans lr.subset
  have lcl : range l ⊆ closure A := fun z hz => (edge.symm.subset (Or.inr hz)).1
  have sec : D ∩ closure A = range l := by
    refine Subset.antisymm ?_ (fun z hz => ⟨lD hz,lcl hz⟩)
    rintro z ⟨zd,za⟩
    have zf : z ∈ frontier A := ⟨za,fun h => side_sub _ _ (cut.cover.subset (Or.inl (interior_subset h))).1 zd⟩
    rcases edge.subset zf with ha|hl
    · rcases ends.subset ⟨ha,zd⟩ with h|h
      · exact ⟨0,l.source.trans h.symm⟩
      · exact ⟨1,l.target.trans h.symm⟩
    · exact hl
  let K := OnePoint.some ⁻¹' closure A
  have sub : closure A ⊆ range (OnePoint.some : ℂ → Y) :=
    fun z hz => OnePoint.ne_infty_iff_exists.mp (fun h => compact (h ▸ hz))
  let k : K ≃ₜ closure A :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage K).trans (Homeomorph.setCongr (image_preimage_eq_of_subset sub))
  obtain ⟨e,eu⟩ := sphere_domain_disk cut.open_left cut.connected_left cut.circle_left
  let E := OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph (OnePoint.some : ℂ → Y)
  have elt (z : I) : l z ∈ E.target := by
    have et : E.target = range (OnePoint.some : ℂ → Y) := by simp [E]
    rw [et]
    exact sub (lcl (mem_range_self z))
  have bcoe (z : I) : ((E.symm (l z) : ℂ):Y) = l z := E.right_inv (elt z)
  let b : Path (w s) (w t) := ⟨⟨E.symm ∘ l,E.continuousOn_symm.comp_continuous l.continuous elt⟩,
    OnePoint.coe_injective ((bcoe 0).trans l.source),OnePoint.coe_injective ((bcoe 1).trans l.target)⟩
  let a : Path (w s) (w t) := ⟨⟨fun z => w (s+(t-s)*z.val),
    cw.comp (continuous_const.add (continuous_const.mul continuous_subtypeVal))⟩,by simp,by simp⟩
  have ac' : ∀ z : I, (a z : Y) = α z := fun _ => rfl
  have bc' : ∀ z : I, (b z : Y) = l z := bcoe
  have ar : OnePoint.some ⁻¹' range α = range a := by
    ext z; constructor
    · rintro ⟨r,hr⟩; exact ⟨r,OnePoint.coe_injective ((ac' r).trans hr)⟩
    · rintro ⟨r,rfl⟩; exact ⟨r,(ac' r).symm⟩
  have br : OnePoint.some ⁻¹' range l = range b := by
    ext z; constructor
    · rintro ⟨r,hr⟩; exact ⟨r,OnePoint.coe_injective ((bc' r).trans hr)⟩
    · rintro ⟨r,rfl⟩; exact ⟨r,(bc' r).symm⟩
  have first' : π ⁻¹' range f ∩ K = range a := by
    rw [← ar,← first]
    ext z; constructor
    · rintro ⟨zf,zk⟩; exact ⟨zk,⟨z,zf,rfl⟩⟩
    · rintro ⟨zk,⟨q,qf,eq⟩⟩; exact ⟨OnePoint.coe_injective eq ▸ qf,zk⟩
  have second' : π ⁻¹' range g ∩ K = range b := by
    rw [← br,← sec]
    ext z; constructor
    · rintro ⟨zg,zk⟩; exact ⟨finite_line_mem'.mpr (ref ⟨zk,zg⟩),zk⟩
    · rintro ⟨zd,zk⟩
      obtain ⟨r,hr⟩ := finite_line_mem'.mp zd
      exact ⟨⟨r,(pv r).symm.trans (congrArg π hr)⟩,zk⟩
  let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  let disk := e.trans k.symm
  let R0 := DiskRegion.of_homeomorph disk
  have interiorEq : interior K = OnePoint.some ⁻¹' A := by
    ext z
    constructor
    · intro zi
      let q := disk.symm ⟨z,interior_subset zi⟩
      have qz : (disk q).val = z := by simp [q]
      have qe : (e q).val = ((disk q).val:Y) := by
        change (e q).val = (k (disk q)).val
        rw [show k (disk q) = e q from k.apply_symm_apply _]
      change (z:Y) ∈ A
      rw [← qz,← qe]
      exact (eu q).mpr ((R0.interior_eq q).mp (by change (disk q).val ∈ interior K; rwa [qz]))
    · intro za
      let q := disk.symm ⟨z,subset_closure za⟩
      have qz : (disk q).val = z := by simp [q]
      have qe : (e q).val = ((disk q).val:Y) := by
        change (e q).val = (k (disk q)).val
        rw [show k (disk q) = e q from k.apply_symm_apply _]
      have qmem : ‖q.val‖ < 1 := (eu q).mp (by rw [qe,qz]; exact za)
      have hh := (R0.interior_eq q).mpr qmem
      change (disk q).val ∈ interior K at hh
      rwa [qz] at hh
  have ee : frontier K = OnePoint.some ⁻¹' frontier A := by
    have kc : IsClosed K := isClosed_closure.preimage OnePoint.continuous_coe
    rw [frontier,kc.closure_eq,interiorEq,frontier,cut.open_left.interior_eq]
    rfl
  have meet : range a ∩ range b = ({w s,w t} : Set ℂ) := by
    refine Subset.antisymm ?_ (pair_subset_iff.mpr ⟨⟨⟨0,a.source⟩,⟨0,b.source⟩⟩,⟨⟨1,a.target⟩,⟨1,b.target⟩⟩⟩)
    rintro z ⟨za,zb⟩
    have m := ends.subset ⟨ar.symm.subset za,lD (br.symm.subset zb)⟩
    exact m.elim (fun h => Or.inl (OnePoint.coe_injective h)) (fun h => Or.inr (OnePoint.coe_injective h))
  let R : EmbeddedBigon (∅ : Set ℂ) (π ⁻¹' range f) (π ⁻¹' range g) :=
    ⟨K,e.trans k.symm,w s,w t,a,b,
      fun z z' h => ia (congrArg OnePoint.some h),fun z z' h => il ((bc' z).symm.trans ((congrArg OnePoint.some h).trans (bc' z'))),
      first',second',by rw [ee,edge,preimage_union,ar,br],meet,disjoint_empty _⟩
  refine ⟨R,?_⟩
  have ggap (r : ℝ) (hr : r ∈ Ioo s t) : f r ∉ range g := by
    intro h
    have mem : w r ∈ K := (cut.seam.symm.subset (by rw [planarLineArc_range st]; exact ⟨_,⟨r,Ioo_subset_Icc_self hr,rfl⟩,rfl⟩)).1.1
    exact gap r hr (ref ⟨mem,(show π (w r) ∈ range g by rwa [pw])⟩)
  exact fun he => (hf.surface_gap_lt_period two st ggap).2 (by simpa [R,pw] using he)


/-- Repeated meetings in the planar covering yield an embedded empty
bigon downstairs, when both curves have injective lifts and their
intersection contains at least two distinct points. -/
theorem planar_cover_bigon_of_repeat {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {π : ℂ → S} (cov : IsCoveringMap π)
    {f g : ℝ → S} (hf : Simple f) (hg : Simple g) (cross : CrossesLocally (range f) (range g))
    (injf : ∀ w : ℝ → ℂ, Continuous w → (∀ t, π (w t) = f t) → Injective w)
    (injg : ∀ w : ℝ → ℂ, Continuous w → (∀ t, π (w t) = g t) → Injective w)
    (two : (range f ∩ range g).Nontrivial)
    {u w : ℝ → ℂ} (cu : Continuous u) (cw : Continuous w)
    (pu : ∀ t, π (u t) = f t) (pw : ∀ t, π (w t) = g t)
    {s t : ℝ} (ne : s ≠ t) (hs : u s ∈ range w) (ht : u t ∈ range w) :
    Nonempty (EmbeddedBigon (∅ : Set S) (range f) (range g)) := by
  classical
  obtain ⟨L,start,over,fiber,apart⟩ := hg.preimage_union_lifts cov
  let i : π ⁻¹' {g 0} := ⟨w 0,pw 0⟩
  have eq : (L i : ℝ → ℂ) = w := cov.eq_of_comp_eq (L i).continuous cw
    (funext fun t => (over i t).trans (pw t).symm) 0 (start i)
  have hit : ∃ (j : π ⁻¹' {g 0}) (a b : ℝ), a ≠ b ∧ u a ∈ range (L j) ∧ u b ∈ range (L j) :=
    ⟨i,s,t,ne,eq.symm ▸ hs,eq.symm ▸ ht⟩
  have emb (j : π ⁻¹' {g 0}) := hg.lift_closed_embedding cov (L j).continuous (over j) (injg _ (L j).continuous (over j))
  choose F cf fo zero _ _ using fun j => proper_line_signed_coordinate (emb j)
  have signs (j : π ⁻¹' {g 0}) (t : ℝ) (h : u t ∈ range (L j)) :
      (∃ᶠ a in 𝓝 t, F j (u a) < 0) ∧ (∃ᶠ a in 𝓝 t, 0 < F j (u a)) := by
    apply surface_lift_crossing_sign cov.isLocalHomeomorph hf cross cu pu (cf j) (fo j) _ ((zero j _).mp h)
    intro z hz
    obtain ⟨r,hr⟩ := (zero j _).mpr hz
    exact ⟨r,(over j r).symm.trans (congrArg π hr)⟩
  obtain ⟨j,a,b,ab,ad,bd,gap,_,_⟩ := surface_return_gap_of_lines hf hg.circle cross cu pu
    (fun k => range (L k)) F cf zero apart (fun k => isPreconnected_range (L k).continuous) fiber signs two hit
  let v : ℝ → ℂ := L j
  have vg (t : ℝ) : π (v t) = g t := over j t
  have arcGap (r : ℝ) (hr : r ∈ Ioo a b) : u r ∉ range v := by
    rintro ⟨z,hz⟩
    exact gap r hr ⟨z,(vg z).symm.trans ((congrArg π hz).trans (pu r))⟩
  obtain ⟨p,A,B,hp,cut,nc⟩ := bounded_return_cut (emb j) cu (injf u cu pu) ab ad bd arcGap
  have ref := bounded_cut_reference_clear cov hg injg (L j).continuous vg ab ad bd
    (fun r hr => by rw [pu]; exact gap r hr) cut nc
  obtain ⟨q,c,d,E,H,cq,pq,cd,cv,dv,qgap,k,sub,empty⟩ :=
    planar_innermost_cap cov hf hg cross injf (emb j) vg cu pu ab ad bd arcGap hp cut nc
  obtain ⟨G,distinct⟩ := bounded_empty_cap_bigonic cov hf hg cross two (emb j) vg cq (injf q cq pq)
    pq cd cv dv qgap hp k (fun h => nc (closure_mono sub h)) empty
    (fun z hz => ref.2 ⟨closure_mono sub hz.1,hz.2⟩)
  let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  exact EmbeddedBigon.descend cov (P:=∅) G hf.circle hg.circle distinct

/-- Global empty-bigon existence for transversely intersecting freely
homotopic essential simple curves on a surface with a planar
universal covering. All hypotheses are topological. -/
theorem _root_.Surface.Curves.Free.planar_embedded_bigon {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {π : ℂ → S} (cov : IsCoveringMap π) (surj : Surjective π)
    {f g : ℝ → S} (hf : Simple f) (hg : Simple g)
    (cross : CrossesLocally (range f) (range g)) (free : Free ∅ f g)
    (injg : ∀ w : ℝ → ℂ, Continuous w → (∀ t, π (w t) = g t) → Injective w)
    (two : (range f ∩ range g).Nontrivial) :
    Nonempty (EmbeddedBigon (∅ : Set S) (range f) (range g)) := by
  obtain ⟨u,v,cu,cv,pu,pv,s,t,st,hs,ht⟩ := free.planar_repeat_hit cov surj hf hg cross injg two.nonempty
  exact planar_cover_bigon_of_repeat cov hf hg cross (fun _ c p => free.injective_lifts cov hf hg injg c p) injg two cu cv pu pv st hs ht


/-- Each nonminimal pair with at least two crossings can be simplified
by a supported ambient isotopy deleting two crossings, with the
remaining crossings still transverse. -/
theorem _root_.Surface.Curves.Free.planar_bigon_decrease {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {π : ℂ → S} (cov : IsCoveringMap π) (surj : Surjective π)
    {f g : ℝ → S} (hf : Simple f) (hg : Simple g)
    (cross : CrossesLocally (range f) (range g)) (free : Free ∅ f g)
    (injg : ∀ w : ℝ → ℂ, Continuous w → (∀ t, π (w t) = g t) → Injective w)
    (two : (range f ∩ range g).Nontrivial) :
    ∃ C', CurveIsotopic ∅ (range f) C' ∧ CrossesLocally C' (range g) ∧
      (C' ∩ range g).Finite ∧ (C' ∩ range g).ncard + 2 = (range f ∩ range g).ncard := by
  obtain ⟨E⟩ := free.planar_embedded_bigon cov surj hf hg cross injg two
  exact E.decrease hf.circle hg.circle isClosed_empty cross
    (cross.finite (isCompact_iff_compactSpace.mpr hf.circle.some.symm.compactSpace)
      (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace))


/-- On a planar covering, the complete sequence of bigon removals leaves
at most one crossing. The possible single crossing is explicit:
excluding it on orientable surfaces needs an additional parity or
coorientation argument. -/
theorem _root_.Surface.Curves.Free.planar_reduce_to_at_most_one {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {π : ℂ → S} (cov : IsCoveringMap π) (surj : Surjective π)
    {f g : ℝ → S} (hf : Simple f) (hg : Simple g)
    (cross : CrossesLocally (range f) (range g)) (free : Free ∅ f g)
    (injg : ∀ w : ℝ → ℂ, Continuous w → (∀ t, π (w t) = g t) → Injective w) :
    ∃ u : ℝ → S, Simple u ∧ Free ∅ u g ∧ CurveIsotopic ∅ (range f) (range u) ∧
      CrossesLocally (range u) (range g) ∧ (range u ∩ range g).Subsingleton := by
  obtain ⟨u,hu,hom,iso,cr,no⟩ := free.surface_remove_bigons hf hg isClosed_empty cross
  refine ⟨u,hu,hom,iso,cr,?_⟩
  by_contra h
  exact no (hom.planar_embedded_bigon cov surj hu hg cr injg (not_subsingleton_iff.mp h))


end Surface.Bigon
end
