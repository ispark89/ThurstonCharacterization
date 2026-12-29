/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinMotion
public import Foundations.SurfaceTopology.Separation.SphereCut

/-! # Local straightening of a Jordan circle
Close a short segment by an arc on the rim of a coordinate disk. Planar
Schönflies and the logarithm give a coordinate rectangle with a straight
divider. No bicollar of the original Jordan curve is required. -/
@[expose] public section
open HyperbolicSurface.Representatives Surface.Disk Surface.Separation
open Set Function Topology Surface Thurston Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

private theorem between_hits {a b t : ℝ} (at' : a < t) (tb : t < b)
    {u : ℝ → ℝ} (cu : ContinuousOn u (Icc a b)) (ut : u t = 0)
    (ua : 0 < u a) (ub : 0 < u b) :
    ∃ l r R : ℝ, l < t ∧ t < r ∧ Icc l r ⊆ Icc a b ∧ 0 < R ∧
      u l = R ∧ u r = R ∧ ∀ z ∈ Ioo l r, u z < R := by
  let R := min (u a) (u b)
  have pos : 0 < R := lt_min ua ub
  have left := cu.mono (Icc_subset_Icc le_rfl tb.le)
  have right := cu.mono (Icc_subset_Icc at'.le le_rfl)
  obtain ⟨i,hi,ei⟩ := intermediate_value_Icc' at'.le left (show R ∈ Icc (u t) (u a)
    from ⟨ut.symm ▸ pos.le,min_le_left _ _⟩)
  obtain ⟨j,hj,ej⟩ := intermediate_value_Icc tb.le right (show R ∈ Icc (u t) (u b)
    from ⟨ut.symm ▸ pos.le,min_le_right _ _⟩)
  have kl : IsCompact (Icc a t ∩ u ⁻¹' {R}) :=
    isCompact_Icc.of_isClosed_subset (left.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  have kr : IsCompact (Icc t b ∩ u ⁻¹' {R}) :=
    isCompact_Icc.of_isClosed_subset (right.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨l,⟨⟨al,lt'⟩,el⟩,ml⟩ := kl.exists_isGreatest ⟨i,hi,ei⟩
  obtain ⟨r,⟨⟨tr,rb⟩,er⟩,mr⟩ := kr.exists_isLeast ⟨j,hj,ej⟩
  change u l = R at el
  change u r = R at er
  refine ⟨l,r,R,lt'.lt_of_ne (fun h => pos.ne ((ut.symm.trans (congrArg u h.symm)).trans el)),
    tr.lt_of_ne (fun h => pos.ne ((ut.symm.trans (congrArg u h)).trans er)),
    Icc_subset_Icc al rb,pos,el,er,?_⟩
  intro z hz
  by_contra! bad
  rcases le_total z t with zt|tz
  · obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' zt (left.mono (Icc_subset_Icc
      (al.trans hz.1.le) le_rfl)) (show R ∈ Icc (u t) (u z) from ⟨ut.symm ▸ pos.le,bad⟩)
    exact hz.1.not_ge (hy.1.trans (ml ⟨⟨al.trans (hz.1.le.trans hy.1),hy.2⟩,ey⟩))
  · obtain ⟨y,hy,ey⟩ := intermediate_value_Icc tz (right.mono (Icc_subset_Icc
      le_rfl (hz.2.le.trans rb))) (show R ∈ Icc (u t) (u z) from ⟨ut.symm ▸ pos.le,bad⟩)
    exact hz.2.not_ge ((mr ⟨⟨hy.1,hy.2.trans (hz.2.le.trans rb)⟩,ey⟩).trans hy.2)

private theorem close_arc {l r R : ℝ} (lr : l < r) (pos : 0 < R)
    {u : ℝ → ℂ} (cu : ContinuousOn u (Icc l r)) (iu : InjOn u (Icc l r))
    (ul : ‖u l‖ = R) (ur : ‖u r‖ = R) (inside : ∀ z ∈ Ioo l r, ‖u z‖ < R) :
    ∃ h : ℂ ≃ₜ ℂ, ∀ z ∈ ball (0:ℂ) R, ‖h z‖ = 1 ↔ z ∈ u '' Icc l r := by
  let e := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let a := Homeomorph.mulLeft₀ (R:ℂ) (by exact_mod_cast pos.ne')
  let K := e '' sphere (0:ℂ) R
  have scaled : a '' sphere (0:ℂ) 1 = sphere (0:ℂ) R := by
    ext z
    obtain ⟨w,rfl⟩ := a.surjective z
    rw [a.injective.mem_set_image,mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm]
    change _ ↔ ‖(R:ℂ) * w‖ = _
    rw [norm_mul,Complex.norm_of_nonneg pos.le]
    exact ⟨fun h => by rw [h,mul_one],fun h => mul_left_cancel₀ pos.ne' (by rwa [mul_one])⟩
  have hk : Nonempty (K ≃ₜ Circle) :=
    ⟨(e.image _).symm.trans ((Homeomorph.setCongr scaled.symm).trans (a.image _).symm)⟩
  have jk := plane_jordan hk
  have ml : e (u l) ∈ K := mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr ul)
  have mr : e (u r) ∈ K := mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr ur)
  have ne := e.injective.ne (show u l ≠ u r from fun eq =>
    lr.ne (iu (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) eq))
  obtain ⟨A,B,split⟩ := Schoenflies.exists_isCutPair jk ml mr ne
  let v (s : ℝ) := l + (r-l)*s
  have iv : Injective v := fun _ _ h => mul_left_cancel₀ (sub_ne_zero.mpr lr.ne') (add_left_cancel h)
  have vim : v '' I = Icc l r := by
    ext y
    constructor
    · rintro ⟨s,⟨h,k⟩,rfl⟩
      unfold v; constructor <;> nlinarith
    · rintro ⟨h,k⟩
      refine ⟨(y-l)/(r-l),⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩,?_⟩
      unfold v; field_simp; ring
  let F := e ∘ u
  have cm : ContinuousOn F (Icc l r) := e.continuous.comp_continuousOn cu
  have im : InjOn F (Icc l r) := fun _ hz _ hw h => iu hz hw (e.injective h)
  have vm : MapsTo v I (Icc l r) := mapsTo_iff_image_subset.mpr vim.subset
  have arc : Schoenflies.IsArcBetween (F '' Icc l r) (e (u l)) (e (u r)) :=
    ⟨F ∘ v, cm.comp (by unfold v; fun_prop) vm, im.comp iv.injOn vm,
     by rw [image_comp,vim],by simp [F,v],by simp [F,v]⟩
  have j := Schoenflies.isJordanCurve_union split.fst arc (by
    rintro _ hp ⟨t,ht,rfl⟩
    have m : u t ∈ sphere (0:ℂ) R := e.injective.mem_set_image.mp (split.fst_subset hp)
    rcases ht.1.eq_or_lt with h|h
    · exact Or.inl (congrArg F h.symm)
    rcases ht.2.eq_or_lt with k|k
    · exact Or.inr (congrArg F k)
    exact ((inside t ⟨h,k⟩).ne (mem_sphere_zero_iff_norm.mp m)).elim)
  let W := A ∪ F '' Icc l r
  have wh : Nonempty (↥(e.symm '' W) ≃ₜ Circle) :=
    ⟨(e.symm.image W).symm.trans ((j.homeomorph jk).some.trans hk.some)⟩
  obtain ⟨h,he⟩ := round_plane_jordan wh
  refine ⟨h,fun z hz => ?_⟩
  rw [← mem_sphere_zero_iff_norm,← he,h.injective.mem_set_image,e.image_symm,mem_preimage]
  have notA : e z ∉ A := fun m => (mem_ball_zero_iff.mp hz).ne
    (mem_sphere_zero_iff_norm.mp (e.injective.mem_set_image.mp (split.fst_subset m)))
  change e z ∈ A ∪ (e ∘ u) '' _ ↔ _
  rw [mem_union, or_iff_right notA,image_comp,e.injective.mem_set_image]

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  {C : Set S} {x : S}

theorem local_jordan_chart (hc : Nonempty (C ≃ₜ Circle)) (hx : x ∈ C) :
    ∃ c : OpenPartialHomeomorph S (ℝ × ℝ), x ∈ c.source ∧ c x = (0,0) ∧
      ∀ᶠ y in 𝓝 x, y ∈ C ↔ (c y).1 = 0 := by
  let f := walk hc.some.symm
  have hf : Simple f := walk_simple _
  have hr : range f = C := walk_range _
  obtain ⟨t,rfl⟩ := hr.symm.subset hx
  let d := (chartAt Plane (f t)).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  let φ := d.transHomeomorph (Homeomorph.addRight (-d (f t)))
  have src : f t ∈ φ.source := mem_chart_source Plane _
  have zero : φ (f t) = 0 := add_neg_cancel _
  obtain ⟨W,ow,wt,iw⟩ := hf.cover.isLocalHomeomorph.isLocallyInjective t
  obtain ⟨a',b',⟨la,tb⟩,s'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (ow.mem_nhds wt) (hf.cont.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds src)))
  obtain ⟨a,aa,at'⟩ := exists_between la
  obtain ⟨b,bt,bb⟩ := exists_between tb
  have s : Icc a b ⊆ W ∩ f ⁻¹' φ.source :=
    fun _ h => s' ⟨aa.trans_le h.1,h.2.trans_lt bb⟩
  let u := φ ∘ f
  have cu : ContinuousOn u (Icc a b) :=
    φ.continuousOn.comp hf.cont.continuousOn (fun _ h => (s h).2)
  have iu : InjOn u (Icc a b) := fun _ h _ k m =>
    iw (s h).1 (s k).1 (Subtype.ext (φ.injOn (s h).2 (s k).2 m))
  have pos {y : ℝ} (hy : y ∈ Icc a b) (ne : y ≠ t) : 0 < ‖u y‖ :=
    norm_pos_iff.mpr (fun h => ne (iu hy ⟨at'.le,bt.le⟩ (h.trans zero.symm)))
  obtain ⟨l,r,R,lt',tr,sub,rp,ul,ur,inside⟩ :=
    between_hits at' bt cu.norm (by simp [u,zero])
      (pos (left_mem_Icc.mpr (at'.trans bt).le) at'.ne)
      (pos (right_mem_Icc.mpr (at'.trans bt).le) bt.ne')
  obtain ⟨h,round⟩ := close_arc (lt'.trans tr) rp (cu.mono sub) (iu.mono sub) ul ur inside
  have near : ∀ᶠ y in 𝓝 (f t), y ∈ C ↔ ‖h (φ y)‖ = 1 := by
    have op := hf.cover.isOpenMap _ (show IsOpen (Ioo l r) from isOpen_Ioo)
    obtain ⟨N,on',ne⟩ := isOpen_induced_iff.mp op
    have nt : f t ∈ N := show rangeFactorization f t ∈ Subtype.val ⁻¹' N from
      ne.symm.subset (mem_image_of_mem _ ⟨lt',tr⟩)
    have m : φ (f t) ∈ ball 0 R := zero.symm ▸ mem_ball_self rp
    filter_upwards [on'.mem_nhds nt, φ.open_source.mem_nhds src,
      (φ.continuousAt src).preimage_mem_nhds (isOpen_ball.mem_nhds m)] with y yn ys yb
    rw [round _ yb,← hr]
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨w,hw,e⟩ := ne.subset (show rangeFactorization f z ∈ Subtype.val ⁻¹' N from yn)
      exact ⟨w,Ioo_subset_Icc_self hw,congrArg φ (congrArg (fun v : range f => v.val) e)⟩
    · rintro ⟨z,hz,e⟩
      exact ⟨z,φ.injOn (s (sub hz)).2 ys e⟩
  have norm := near.self_of_nhds.mp (hr.subset (mem_range_self t))
  have nz : h (φ (f t)) ≠ 0 := norm_ne_zero_iff.mp (norm.trans_ne one_ne_zero)
  let b := (φ.transHomeomorph h).transHomeomorph
    (Homeomorph.mulRight₀ _ (inv_ne_zero nz))
  have m : b (f t) = 1 := mul_inv_cancel₀ nz
  let c := (b.trans Complex.expOpenPartialHomeomorph.symm).transHomeomorph
    Complex.equivRealProdCLM.toHomeomorph
  have sc : f t ∈ c.source :=
    ⟨src,show b (f t) ∈ Complex.slitPlane from m.symm ▸ Complex.one_mem_slitPlane⟩
  refine ⟨c,sc,?_,?_⟩
  · change Complex.equivRealProdCLM (Complex.log (b (f t))) = _
    rw [m,Complex.log_one,map_zero]; rfl
  filter_upwards [near,c.open_source.mem_nhds sc] with y hy sy
  change y ∈ C ↔ (Complex.log (b y)).re = 0
  have nz' : b y ≠ 0 := Complex.slitPlane_ne_zero sy.2
  rw [hy,← Real.exp_eq_one_iff,← Complex.norm_exp,Complex.exp_log nz']
  change _ ↔ ‖h (φ y) * (h (φ (f t)))⁻¹‖ = 1
  rw [norm_mul,norm_inv,norm,inv_one,mul_one]

omit [T2Space S] [ChartedSpace Plane S] in
private theorem local_front {V A B : Set S} (f : IsOpen A) (g : IsOpen B)
    (d : Disjoint A B) (parts : A ∪ B = V \ C)
    (sub : V ∩ C ⊆ closure A) : V ∩ frontier A = V ∩ C := by
  rw [frontier,f.interior_eq]
  ext z
  constructor
  · rintro ⟨v,h,n⟩
    by_cases m : z ∈ C
    · exact ⟨v,m⟩
    exact (disjoint_left.mp (d.closure_left g) h
      ((parts.symm.subset ⟨v,m⟩).resolve_left n)).elim
  · exact fun h => ⟨h.1,sub h,fun k => (parts.subset (Or.inl k)).2 h.2⟩

/-- Every Jordan circle has a neighborhood basis of rectangles in
which the complement consists of two domains abutting the entire
portion of the curve in the rectangle. -/
theorem local_jordan (hc : Nonempty (C ≃ₜ Circle)) (hx : x ∈ C)
    {O : Set S} (ho : O ∈ 𝓝 x) :
    ∃ V A B : Set S, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ IsOpen A ∧ IsOpen B ∧
      IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧ A ∪ B = V \ C ∧
      V ∩ frontier A = V ∩ C ∧ V ∩ frontier B = V ∩ C := by
  obtain ⟨c,src,zero,near⟩ := local_jordan_chart hc hx
  have t : (0,0) ∈ c.target := zero ▸ c.map_source src
  have cx : c.symm (0,0) = x := by rw [← zero,c.left_inv src]
  have n := Filter.inter_mem (c.open_target.mem_nhds t)
    ((c.continuousAt_symm t).preimage_mem_nhds (t := O ∩ {y | y ∈ C ↔ (c y).1 = 0})
      (by rw [cx]; exact Filter.inter_mem ho near))
  rw [nhds_prod_eq] at n
  obtain ⟨L,hl,T,ht,m⟩ := Filter.mem_prod_iff.mp n
  obtain ⟨a,b,⟨an,bp⟩,al⟩ := mem_nhds_iff_exists_Ioo_subset.mp hl
  obtain ⟨d,e,⟨dn,ep⟩,de⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  let W := Ioo a b ×ˢ Ioo d e
  let U := Ioo a 0 ×ˢ Ioo d e
  let R := Ioo 0 b ×ˢ Ioo d e
  have all : W ⊆ c.target ∩ c.symm ⁻¹' (O ∩ {y | y ∈ C ↔ (c y).1 = 0}) :=
    fun _ h => m ⟨al h.1,de h.2⟩
  have wt : W ⊆ c.target := all.trans inter_subset_left
  have uw : U ⊆ W := prod_mono (Ioo_subset_Ioo le_rfl bp.le) Subset.rfl
  have rw' : R ⊆ W := prod_mono (Ioo_subset_Ioo an.le le_rfl) Subset.rfl
  let V := c.symm '' W
  let A := c.symm '' U
  let B := c.symm '' R
  have f : IsOpen A :=
    c.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (uw.trans wt)
  have g : IsOpen B :=
    c.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (rw'.trans wt)
  have d' : Disjoint A B := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
    have ez := c.symm.injOn (wt (rw' hw)) (wt (uw hz)) eq
    subst w
    exact hz.1.2.not_ge hw.1.1.le
  have core {z : ℝ × ℝ} (h : z ∈ W) : c.symm z ∈ C ↔ z.1 = 0 := by
    have a : c.symm z ∈ C ↔ (c (c.symm z)).1 = 0 := (all h).2.2
    rwa [c.right_inv (wt h)] at a
  have parts : A ∪ B = V \ C := by
    ext y
    constructor
    · rintro (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
      · exact ⟨mem_image_of_mem _ (uw hz),fun h => hz.1.2.ne ((core (uw hz)).mp h)⟩
      · exact ⟨mem_image_of_mem _ (rw' hz),fun h => hz.1.1.ne' ((core (rw' hz)).mp h)⟩
    · rintro ⟨⟨z,hz,rfl⟩,h⟩
      rcases lt_or_gt_of_ne (mt (core hz).mpr h) with l|r
      · exact Or.inl ⟨z,⟨⟨hz.1.1,l⟩,hz.2⟩,rfl⟩
      · exact Or.inr ⟨z,⟨⟨r,hz.1.2⟩,hz.2⟩,rfl⟩
  have mid : IsConnected (Ioo d e) := isConnected_Ioo (dn.trans ep)
  refine ⟨V,A,B,c.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) wt,
    ⟨(0,0),⟨⟨an,bp⟩,⟨dn,ep⟩⟩,cx⟩,?_,f,g,
    ((isConnected_Ioo an).prod mid).image _ (c.continuousOn_symm.mono (uw.trans wt)),
    ((isConnected_Ioo bp).prod mid).image _ (c.continuousOn_symm.mono (rw'.trans wt)),
    d',parts,local_front f g d' parts ?_,
    local_front g f d'.symm ((union_comm _ _).trans parts) ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (all hz).2.1
  · rintro _ ⟨⟨z,hz,rfl⟩,h⟩
    apply mem_closure_image (c.continuousAt_symm (wt hz))
    unfold U
    rw [closure_prod_eq,closure_Ioo an.ne]
    exact ⟨⟨hz.1.1.le,((core hz).mp h).le⟩,subset_closure hz.2⟩
  · rintro _ ⟨⟨z,hz,rfl⟩,h⟩
    apply mem_closure_image (c.continuousAt_symm (wt hz))
    unfold R
    rw [closure_prod_eq,closure_Ioo bp.ne]
    exact ⟨⟨((core hz).mp h).ge,hz.1.2.le⟩,subset_closure hz.2⟩

end Surface.Epstein
end
