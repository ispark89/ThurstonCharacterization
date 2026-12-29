/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.SurfaceInvariance
public import Foundations.SurfaceTopology.Bigon.EmptyBigon

@[expose] public section
open Surface.Disk Surface.Curves
/-! # The quadrant at a transverse corner

The germ of an embedded arc beginning at a crossing cannot run in
both directions of one axis. The two negative axes are therefore
outside the bigon. Connectedness of the remaining sectors and
the density of the interior of the embedded disk determine the
positive quadrant. -/
open Set Function Topology Surface Thurston Metric Filter
open scoped unitInterval
noncomputable section
namespace Surface.Bigon

/-- At the first endpoint of an embedded arc, a continuous real
coordinate which vanishes only at that endpoint locally has one sign. -/
theorem endpoint_coordinate_sign {S : Type} [TopologicalSpace S] [T2Space S]
    {x y : S} (a : Path x y) (ia : Injective a) (h : S → ℝ)
    (hx : h x = 0) {W : Set S} (wo : IsOpen W) (xw : x ∈ W)
    (ch : ContinuousOn h W) (nz : ∀ z ∈ W, z ∈ range a → h z = 0 → z = x) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ z in 𝓝 x, z ∈ range a → 0 ≤ ε * h z := by
  have nb : a ⁻¹' W ∈ 𝓝 (0:I) := a.continuous.continuousAt.preimage_mem_nhds
    (wo.mem_nhds (a.source.symm ▸ xw))
  obtain ⟨r,rp,rs⟩ := Metric.mem_nhds_iff.mp nb
  let d := min (r/2) (1/2)
  have dp : 0 < d := lt_min (by positivity) (by norm_num)
  have dr : d < r := (min_le_left _ _).trans_lt (by linarith)
  have d1 : d ≤ 1/2 := min_le_right _ _
  let t : I := ⟨d,dp.le,by linarith⟩
  have tw (s : I) (hs : s ≤ t) : a s ∈ W := by
    apply rs
    rw [mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |s.val - 0| < r
    rw [sub_zero,abs_of_nonneg s.property.1]
    exact (show s.val ≤ d from hs).trans_lt dr
  let L := Ioc (0:I) t
  let g := h ∘ a
  have co : IsPreconnected (g '' L) := isPreconnected_Ioc.image g
    (ch.comp a.continuous.continuousOn (fun s hs => tw s hs.2))
  have nn (s : I) (hs : s ∈ L) : g s ≠ 0 := by
    intro he
    have eq := nz _ (tw s hs.2) (mem_range_self s) he
    exact hs.1.ne (ia (a.source.trans eq.symm))
  have no : g '' L ⊆ Iio 0 ∪ Ioi 0 := by
    rintro _ ⟨s,hs,rfl⟩
    exact (lt_or_gt_of_ne (nn s hs))
  have tt : t ∈ L := ⟨dp,le_rfl⟩
  have sign : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ L, 0 ≤ ε * g s := by
    rcases lt_or_gt_of_ne (nn t tt) with neg|pos
    · have all := co.subset_left_of_subset_union isOpen_Iio isOpen_Ioi
        (disjoint_left.mpr (fun z hz hz' => (show z < (0:ℝ) from hz).not_ge hz'.le)) no
        ⟨g t,mem_image_of_mem _ tt,neg⟩
      exact ⟨-1,Or.inr rfl,fun s hs => by have h : g s < 0 := all (mem_image_of_mem _ hs); linarith⟩
    · have all := co.subset_right_of_subset_union isOpen_Iio isOpen_Ioi
        (disjoint_left.mpr (fun z hz hz' => (show z < (0:ℝ) from hz).not_ge hz'.le)) no
        ⟨g t,mem_image_of_mem _ tt,pos⟩
      exact ⟨1,Or.inl rfl,fun s hs => by have h : 0 < g s := all (mem_image_of_mem _ hs); simpa using h.le⟩
  obtain ⟨ε,he,sign⟩ := sign
  let K := a '' Ici t
  have kt : IsCompact (Ici t) := by
    rw [show (Ici t : Set I) = Icc t 1 from by ext s; exact ⟨fun h => ⟨h,le_top⟩,fun h => h.1⟩]
    exact isCompact_Icc
  have kc : IsClosed K := (kt.image a.continuous).isClosed
  have xk : x ∉ K := by
    rintro ⟨s,hs,eq⟩
    have h := ia (eq.trans a.source.symm)
    subst s
    exact dp.not_ge hs
  refine ⟨ε,he,?_⟩
  filter_upwards [kc.isOpen_compl.mem_nhds xk] with z hz
  rintro ⟨s,rfl⟩
  by_cases s0 : s = 0
  · rw [s0,a.source,hx,mul_zero]
  · have sl : s ∈ L := ⟨lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm s0),
      le_of_not_ge (fun h => hz ⟨s,h,rfl⟩)⟩
    exact sign s sl

/-- The disk is the closure of its ambient interior. -/
theorem _root_.Surface.Disk.DiskRegion.closure_interior {S : Type} [TopologicalSpace S] [T2Space S]
    {B : Set S} (R : DiskRegion B) : closure (interior B) = B := by
  have bc : IsClosed B := (isCompact_iff_compactSpace.mpr R.e.compactSpace).isClosed
  refine Subset.antisymm (bc.closure_subset_iff.mpr interior_subset) ?_
  intro x hx
  let z := R.e.symm ⟨x,hx⟩
  let f : UnitDisk → S := fun q => (R.e q).val
  have cf : Continuous f := continuous_subtypeVal.comp R.e.continuous
  have dense : Dense {q : UnitDisk | ‖q.val‖ < 1} := by
    rw [dense_iff_closure_eq]
    rw [show {q : UnitDisk | ‖q.val‖ < 1} = Subtype.val ⁻¹' ball (0:ℂ) 1 from by
      ext q; simp [mem_ball,dist_zero_right]]
    apply eq_univ_of_forall
    intro q
    rw [closure_subtype,show (Subtype.val : UnitDisk → ℂ) '' (Subtype.val ⁻¹' ball (0:ℂ) 1) =
      ball 0 1 from by
        rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_left.mpr ball_subset_closedBall]]
    rw [closure_ball _ one_ne_zero]
    exact q.property
  have hz : z ∈ closure {q : UnitDisk | ‖q.val‖ < 1} := dense z
  have mem := image_closure_subset_closure_image cf (mem_image_of_mem f hz)
  have sub : f '' {q : UnitDisk | ‖q.val‖ < 1} ⊆ interior B := by
    rintro _ ⟨q,hq,rfl⟩
    exact (R.interior_eq q).mpr hq
  have eq : f z = x := congrArg Subtype.val (R.e.apply_symm_apply ⟨x,hx⟩)
  rw [← eq]
  exact closure_mono sub mem


/-- A signed axes chart at the corner determines the disk germ. -/
theorem quadrant_of_signed_axes {S : Type} [TopologicalSpace S] [T2Space S]
    {B C D : Set S} {x : S} (R : DiskRegion B)
    (xb : x ∈ B) (edge : frontier B ⊆ C ∪ D)
    (bc : C ∩ B ⊆ frontier B) (bd : D ∩ B ⊆ frontier B)
    (e : OpenPartialHomeomorph S ℂ) (xs : x ∈ e.source) (center : e x = 0)
    {V : Set S} (vo : IsOpen V) (xv : x ∈ V)
    (fc : ∀ y ∈ V, y ∈ C ↔ (e y).im = 0)
    (fd : ∀ y ∈ V, y ∈ D ↔ (e y).re = 0)
    (sc : ∀ y ∈ V, y ∈ C ∩ B → 0 ≤ (e y).re)
    (sd : ∀ y ∈ V, y ∈ D ∩ B → 0 ≤ (e y).im) : Nonempty (BigonCorner B C D x) := by
  have cl : IsClosed B := (isCompact_iff_compactSpace.mpr R.e.compactSpace).isClosed
  have xt : (0:ℂ) ∈ e.target := center ▸ e.map_source xs
  have xorig : e.symm 0 = x := by rw [← center,e.left_inv xs]
  have nb := inter_mem (e.open_target.mem_nhds xt)
    ((e.continuousAt_symm xt).preimage_mem_nhds (show V ∈ 𝓝 (e.symm 0) from xorig.symm ▸ vo.mem_nhds xv))
  obtain ⟨r,rp,rs⟩ := Metric.mem_nhds_iff.mp nb
  let U := ball (0:ℂ) r
  have tgt : U ⊆ e.target := fun z hz => (rs hz).1
  have invV (z : ℂ) (hz : z ∈ U) : e.symm z ∈ V := (rs hz).2
  let W := e.symm '' U
  have wo : IsOpen W := e.symm.isOpen_image_of_subset_source isOpen_ball tgt
  have xw : x ∈ W := ⟨0,mem_ball_self rp,xorig⟩
  have ws : W ⊆ e.source := by rintro _ ⟨z,hz,rfl⟩; exact e.map_target (tgt hz)
  have wv : W ⊆ V := by rintro _ ⟨z,hz,rfl⟩; exact invV z hz
  have dis : Disjoint (Bᶜ) (interior B) := disjoint_left.mpr (fun p hp hi => hp (interior_subset hi))
  have split {K : Set ℂ} (sub : K ⊆ U) (avoid : ∀ z ∈ K, e.symm z ∉ frontier B) :
      e.symm '' K ⊆ Bᶜ ∪ interior B := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases h : e.symm z ∈ B
    · exact Or.inr (by by_contra no; exact avoid z hz ⟨subset_closure h,no⟩)
    · exact Or.inl h
  have notfrontRe : ∀ z ∈ U, z.re < 0 → e.symm z ∉ frontier B := by
    intro z hz hn hf
    have hb : e.symm z ∈ B := cl.closure_eq ▸ hf.1
    rcases edge hf with hc|hd
    · have h := sc _ (invV z hz) ⟨hc,hb⟩
      rw [e.right_inv (tgt hz)] at h
      linarith
    · have h := (fd _ (invV z hz)).mp hd
      rw [e.right_inv (tgt hz)] at h
      linarith
  have notfrontIm : ∀ z ∈ U, z.im < 0 → e.symm z ∉ frontier B := by
    intro z hz hn hf
    have hb : e.symm z ∈ B := cl.closure_eq ▸ hf.1
    rcases edge hf with hc|hd
    · have h := (fc _ (invV z hz)).mp hc
      rw [e.right_inv (tgt hz)] at h
      linarith
    · have h := sd _ (invV z hz) ⟨hd,hb⟩
      rw [e.right_inv (tgt hz)] at h
      linarith
  let L := U ∩ {z : ℂ | z.re < 0}
  let M := U ∩ {z : ℂ | z.im < 0}
  have lco : IsPreconnected (e.symm '' L) :=
    ((convex_ball (0:ℂ) r).inter (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear 0)).isPreconnected.image _
      (e.continuousOn_symm.mono (inter_subset_left.trans tgt))
  have mco : IsPreconnected (e.symm '' M) :=
    ((convex_ball (0:ℂ) r).inter (convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear 0)).isPreconnected.image _
      (e.continuousOn_symm.mono (inter_subset_left.trans tgt))
  let a : ℂ := (-r/2:ℝ)
  have al : a ∈ L := by
    constructor
    · change a ∈ ball (0:ℂ) r
      rw [mem_ball,dist_zero_right]
      change ‖((-r/2:ℝ):ℂ)‖ < r
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : -r/2 < 0)]
      linarith
    · change ((-r/2:ℝ):ℂ).re < 0
      rw [Complex.ofReal_re]; linarith
  have aout : e.symm a ∉ B := by
    intro ab
    have ac := (fc _ (invV a al.1)).mpr (by rw [e.right_inv (tgt al.1)]; exact Complex.ofReal_im _)
    exact (notfrontRe a al.1 al.2) (bc ⟨ac,ab⟩)
  let b : ℂ := (-r/2:ℝ) • Complex.I
  have bl : b ∈ M := by
    constructor
    · change b ∈ ball (0:ℂ) r
      rw [mem_ball,dist_zero_right]
      change ‖(-r/2:ℝ) • Complex.I‖ < r
      rw [norm_smul,Real.norm_eq_abs,abs_of_neg (by linarith : -r/2 < 0),Complex.norm_I,mul_one]
      linarith
    · change ((-r/2:ℝ) • Complex.I).im < 0
      rw [Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one]; linarith
  have bout : e.symm b ∉ B := by
    intro bb
    have bc' := (fd _ (invV b bl.1)).mpr (by
      rw [e.right_inv (tgt bl.1)]; change ((-r/2:ℝ) • Complex.I).re = 0
      rw [Complex.smul_re,Complex.I_re,smul_eq_mul,mul_zero])
    exact (notfrontIm b bl.1 bl.2) (bd ⟨bc',bb⟩)
  have lout := lco.subset_left_of_subset_union cl.isOpen_compl isOpen_interior dis
    (split (K := L) inter_subset_left (fun z hz => notfrontRe z hz.1 hz.2))
    ⟨e.symm a,mem_image_of_mem _ al,aout⟩
  have mout := mco.subset_left_of_subset_union cl.isOpen_compl isOpen_interior dis
    (split (K := M) inter_subset_left (fun z hz => notfrontIm z hz.1 hz.2))
    ⟨e.symm b,mem_image_of_mem _ bl,bout⟩
  have nonneg (z : ℂ) (hz : z ∈ U) (hb : e.symm z ∈ B) :
      0 ≤ z.re ∧ 0 ≤ z.im := by
    constructor
    · exact le_of_not_gt (fun h => lout (mem_image_of_mem _ ⟨hz,h⟩) hb)
    · exact le_of_not_gt (fun h => mout (mem_image_of_mem _ ⟨hz,h⟩) hb)
  let Q := U ∩ ({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im})
  have qco : IsPreconnected (e.symm '' Q) :=
    ((convex_ball (0:ℂ) r).inter ((convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 0).inter
      (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear 0))).isPreconnected.image _
      (e.continuousOn_symm.mono (inter_subset_left.trans tgt))
  have noQ (z : ℂ) (hz : z ∈ Q) : e.symm z ∉ frontier B := by
    intro hf
    rcases edge hf with hc|hd
    · have h := (fc _ (invV z hz.1)).mp hc
      rw [e.right_inv (tgt hz.1)] at h
      exact hz.2.2.ne' h
    · have h := (fd _ (invV z hz.1)).mp hd
      rw [e.right_inv (tgt hz.1)] at h
      exact hz.2.1.ne' h
  have xcl : x ∈ closure (interior B) := R.closure_interior.symm ▸ xb
  obtain ⟨p,hp,pi⟩ := mem_closure_iff.mp xcl W wo xw
  obtain ⟨u,uu,rfl⟩ := hp
  have up := nonneg u uu (interior_subset pi)
  have uq : u ∈ Q := by
    refine ⟨uu,lt_of_le_of_ne up.1 ?_,lt_of_le_of_ne up.2 ?_⟩
    · intro h
      have d := (fd _ (invV u uu)).mpr (by rw [e.right_inv (tgt uu)]; exact h.symm)
      exact (bd ⟨d,interior_subset pi⟩).2 pi
    · intro h
      have c := (fc _ (invV u uu)).mpr (by rw [e.right_inv (tgt uu)]; exact h.symm)
      exact (bc ⟨c,interior_subset pi⟩).2 pi
  have qin := qco.subset_right_of_subset_union cl.isOpen_compl isOpen_interior dis
    (split (K := Q) inter_subset_left noQ) ⟨e.symm u,mem_image_of_mem _ uq,pi⟩
  have qclosure (z : ℂ) (hz : z ∈ U) (h : 0 ≤ z.re ∧ 0 ≤ z.im) : z ∈ closure Q := by
    apply mem_closure_iff_nhds.mpr
    intro O hO
    obtain ⟨s,sp,ss⟩ := Metric.mem_nhds_iff.mp (inter_mem hO (isOpen_ball.mem_nhds hz))
    let δ := s/4
    have dp : 0 < δ := by dsimp [δ]; positivity
    let w := z + δ • ((1:ℂ)+Complex.I)
    have near : w ∈ ball z s := by
      rw [mem_ball,dist_eq_norm]
      change ‖z + δ • ((1:ℂ)+Complex.I) - z‖ < s
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg dp.le]
      have hn : ‖(1:ℂ)+Complex.I‖ ≤ 2 := (norm_add_le _ _).trans_eq (by norm_num)
      exact (mul_le_mul_of_nonneg_left hn dp.le).trans_lt (by dsimp [δ]; linarith)
    have ww := ss near
    refine ⟨w,ww.1,ww.2,?_,?_⟩
    · change 0 < (z + δ • ((1:ℂ)+Complex.I)).re
      rw [Complex.add_re,Complex.smul_re,Complex.add_re,Complex.one_re,Complex.I_re,add_zero,smul_eq_mul,mul_one]
      linarith [h.1]
    · change 0 < (z + δ • ((1:ℂ)+Complex.I)).im
      rw [Complex.add_im,Complex.smul_im,Complex.add_im,Complex.one_im,Complex.I_im,zero_add,smul_eq_mul,mul_one]
      linarith [h.2]
  have all (z : ℂ) (hz : z ∈ U) (h : 0 ≤ z.re ∧ 0 ≤ z.im) : e.symm z ∈ B := by
    by_contra out
    have nh := (e.continuousAt_symm (tgt hz)).preimage_mem_nhds (cl.isOpen_compl.mem_nhds out)
    obtain ⟨w,hw,wq⟩ := mem_closure_iff_nhds.mp (qclosure z hz h) _ nh
    exact hw (interior_subset (qin (mem_image_of_mem _ wq)))
  refine ⟨⟨e,W,wo,xw,ws,center,?_,fun y hy => fc y (wv hy),fun y hy => fd y (wv hy)⟩⟩
  rintro y ⟨z,hz,rfl⟩
  rw [e.right_inv (tgt hz)]
  exact ⟨nonneg z hz,all z hz⟩


/-- A transverse corner of an embedded empty disk bigon has exactly the
quadrant model used by the local removal theorem. No quadrant hypothesis
is required in addition to the ordinary crossing charts. -/
theorem bigon_corner_of_crossing {S : Type} [TopologicalSpace S] [T2Space S]
    {B C D : Set S} {x y : S} (R : DiskRegion B)
    (a b : Path x y) (ia : Injective a) (ib : Injective b)
    (ca : C ∩ B = range a) (db : D ∩ B = range b)
    (edge : frontier B = range a ∪ range b)
    (cross : CrossesLocally C D) : Nonempty (BigonCorner B C D x) := by
  have ax : x ∈ range a := ⟨0,a.source⟩
  have bx : x ∈ range b := ⟨0,b.source⟩
  have xcb := ca.symm.subset ax
  have xdb := db.symm.subset bx
  obtain ⟨e,xs,ctr,fc,fd⟩ := cross x ⟨xcb.1,xdb.1⟩
  obtain ⟨V,hV,vo,xv⟩ := mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds xs) (fc.and fd))
  have vs : V ⊆ e.source := fun z hz => (hV hz).1
  have cv (z : S) (hz : z ∈ V) := (hV hz).2.1
  have dv (z : S) (hz : z ∈ V) := (hV hz).2.2
  obtain ⟨ε,he,sa⟩ := endpoint_coordinate_sign a ia (fun z => (e z).1)
    (congrArg Prod.fst ctr) vo xv (continuous_fst.comp_continuousOn (e.continuousOn.mono vs))
    (fun z hz ha eq => e.injOn (vs hz) xs
      ((Prod.ext eq ((cv z hz).mp (ca.symm.subset ha).1)).trans ctr.symm))
  obtain ⟨η,hn,sb⟩ := endpoint_coordinate_sign b ib (fun z => (e z).2)
    (congrArg Prod.snd ctr) vo xv (continuous_snd.comp_continuousOn (e.continuousOn.mono vs))
    (fun z hz hb eq => e.injOn (vs hz) xs
      ((Prod.ext ((dv z hz).mp (db.symm.subset hb).1) eq).trans ctr.symm))
  have en : ε ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  have nn : η ≠ 0 := by rcases hn with rfl|rfl <;> norm_num
  let h := ((Homeomorph.mulLeft₀ ε en).prodCongr (Homeomorph.mulLeft₀ η nn)).trans
    Complex.equivRealProdCLM.symm.toHomeomorph
  let E := e.transHomeomorph h
  have er (z : S) : (E z).re = ε * (e z).1 := by
    change (Complex.equivRealProdCLM.symm (ε * (e z).1,η * (e z).2)).re = _
    simp [Complex.equivRealProdCLM_symm_apply,Complex.mul_re]
  have ei (z : S) : (E z).im = η * (e z).2 := by
    change (Complex.equivRealProdCLM.symm (ε * (e z).1,η * (e z).2)).im = _
    simp [Complex.equivRealProdCLM_symm_apply,Complex.mul_im]
  have center : E x = 0 := by
    apply Complex.ext
    · rw [er,ctr]; simp
    · rw [ei,ctr]; simp
  obtain ⟨W,hw,wo,xw⟩ := mem_nhds_iff.mp (inter_mem (vo.mem_nhds xv) (sa.and sb))
  have cw (z : S) (hz : z ∈ W) : z ∈ C ↔ (E z).im = 0 := by
    rw [ei,mul_eq_zero]
    exact (cv z (hw hz).1).trans (or_iff_right nn).symm
  have dw (z : S) (hz : z ∈ W) : z ∈ D ↔ (E z).re = 0 := by
    rw [er,mul_eq_zero]
    exact (dv z (hw hz).1).trans (or_iff_right en).symm
  refine quadrant_of_signed_axes R xcb.2 ?_ ?_ ?_ E xs center wo xw cw dw ?_ ?_
  · rw [edge,← ca,← db]
    exact union_subset_union inter_subset_left inter_subset_left
  · rw [ca,edge]
    exact subset_union_left
  · rw [db,edge]
    exact subset_union_right
  · intro z hz hb
    rw [er]
    exact (hw hz).2.1 (ca.subset hb)
  · intro z hz hb
    rw [ei]
    exact (hw hz).2.2 (db.subset hb)


/-- Empty bigon given by the usual embedded disk and its two boundary
arcs. No quadrant charts, interior compatibility, or exterior
accumulation hypotheses are built into this data. -/
structure EmbeddedBigon {S : Type} [TopologicalSpace S]
    (P C D : Set S) where
  B : Set S
  disk : UnitDisk ≃ₜ B
  x : S
  y : S
  a : Path x y
  b : Path x y
  ia : Injective a
  ib : Injective b
  first : C ∩ B = range a
  second : D ∩ B = range b
  edge : frontier B = range a ∪ range b
  meet : range a ∩ range b = {x,y}
  clear : Disjoint B P

/-- An ordinary embedded empty bigon between transverse Jordan curves
supplies all of the input to the supported-removal construction. -/
def EmbeddedBigon.toEmptyBigon {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {P C D : Set S}
    (E : EmbeddedBigon P C D) (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (reg : CrossesLocally C D) : EmptyBigon P C D E.B E.x E.y := by
  let R := DiskRegion.of_homeomorph E.disk
  have left := bigon_corner_of_crossing R E.a E.b E.ia E.ib E.first E.second E.edge reg
  have ra : Injective E.a.symm := E.ia.comp unitInterval.symmHomeomorph.injective
  have rb : Injective E.b.symm := E.ib.comp unitInterval.symmHomeomorph.injective
  have right := bigon_corner_of_crossing R E.a.symm E.b.symm ra rb
    (by rw [Path.symm_range]; exact E.first) (by rw [Path.symm_range]; exact E.second)
    (by rw [Path.symm_range,Path.symm_range]; exact E.edge) reg
  exact ⟨R,E.a,E.b,E.ia,E.ib,E.first,E.second,E.edge,E.meet,E.clear,
    left.some,right.some,empty_bigon_exterior hc hd E.a E.b E.ia E.ib E.first E.second⟩

/-- Empty bigon removal for topologically transverse embedded circles
in an arbitrary Hausdorff surface, fixing the closed marked set.
This removes exactly the two corners and preserves transversality. -/
theorem EmbeddedBigon.remove {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {P C D : Set S} (E : EmbeddedBigon P C D)
    (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (pc : IsClosed P) (reg : CrossesLocally C D) :
    ∃ C', CurveIsotopic P C C' ∧ CrossesLocally C' D ∧
      C' ∩ D = (C ∩ D) \ {E.x,E.y} := by
  exact (E.toEmptyBigon hc hd reg).remove_crossing pc
    ((isCompact_iff_compactSpace.mpr hd.some.symm.compactSpace).isClosed) reg

/-- The numerical form of the removal theorem with no extra local
models or disk interior hypotheses. -/
theorem EmbeddedBigon.decrease {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {P C D : Set S} (E : EmbeddedBigon P C D)
    (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (pc : IsClosed P) (reg : CrossesLocally C D) (fin : (C ∩ D).Finite) :
    ∃ C', CurveIsotopic P C C' ∧ CrossesLocally C' D ∧
      (C' ∩ D).Finite ∧ (C' ∩ D).ncard + 2 = (C ∩ D).ncard := by
  exact (E.toEmptyBigon hc hd reg).decrease pc
    ((isCompact_iff_compactSpace.mpr hd.some.symm.compactSpace).isClosed) reg fin

end Surface.Bigon
end
