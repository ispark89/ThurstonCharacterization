/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Representatives.GeodesicCurves
public import Foundations.SurfaceTopology.Intersection.CrossingFiniteness
public import Foundations.SurfaceTopology.Bigon.SurfaceBigonLift

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Surface.Curves
/-! # Lifts of embedded circles in topological covering spaces

These facts are independent of a metric or a complex structure.
In particular an injective lift of a simple periodic curve is a
closed embedding of the real line, even when the cover has infinitely
many sheets.
-/
open Set Function Topology Filter Surface Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Covering

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
  [T2Space S] {p : T → S} {f : ℝ → S} {u v : ℝ → T}

omit [T2Space S] in
/-- Two lifts of a simple periodic curve which meet differ by an
integer translation of their parameters. -/
theorem _root_.Surface.Curves.Simple.lifts_translate (hf : Simple f) (cov : IsCoveringMap p)
    (cu : Continuous u) (cv : Continuous v)
    (pu : ∀ t, p (u t) = f t) (pv : ∀ t, p (v t) = f t)
    {s t : ℝ} (eq : u s = v t) :
    ∃ n : ℤ, ∀ r, u (r+n) = v r := by
  obtain ⟨n,hn⟩ := hf.inj s t ((pu s).symm.trans ((congrArg p eq).trans (pv t)))
  have h : u ∘ (fun r : ℝ => r + n) = v := by
    refine cov.eq_of_comp_eq (cu.comp (continuous_id.add continuous_const)) cv (funext fun r => ?_) t ?_
    · exact (pu _).trans ((by simpa using (hf.period.zsmul n) r : f (r+n) = f r).trans (pv r).symm)
    · change u (t+n) = v t
      rwa [← hn]
  exact ⟨n,congrFun h⟩

omit [T2Space S] in
/-- Distinct lifted traces of one embedded circle are disjoint. -/
theorem _root_.Surface.Curves.Simple.lift_ranges_equal_or_disjoint (hf : Simple f) (cov : IsCoveringMap p)
    (cu : Continuous u) (cv : Continuous v)
    (pu : ∀ t, p (u t) = f t) (pv : ∀ t, p (v t) = f t) :
    range u = range v ∨ Disjoint (range u) (range v) := by
  by_cases dis : Disjoint (range u) (range v)
  · exact Or.inr dis
  obtain ⟨z,⟨s,hs⟩,t,ht⟩ := not_disjoint_iff.mp dis
  obtain ⟨n,eq⟩ := hf.lifts_translate cov cu cv pu pv (hs.trans ht.symm)
  left
  ext z
  constructor
  · rintro ⟨r,rfl⟩
    refine ⟨r-n,?_⟩
    rw [← eq,sub_add_cancel]
  · rintro ⟨r,rfl⟩
    exact ⟨r+n,eq r⟩

omit [T2Space S] in
/-- Index all lifted traces by the fiber over the initial point.
Every point in the full inverse image lies on one of these lifts. -/
theorem _root_.Surface.Curves.Simple.preimage_union_lifts (hf : Simple f) (cov : IsCoveringMap p) :
    ∃ L : (p ⁻¹' {f 0}) → C(ℝ,T),
      (∀ i, L i 0 = i.val) ∧ (∀ i t, p (L i t) = f t) ∧
      p ⁻¹' range f = ⋃ i, range (L i) ∧
      (∀ i j, range (L i) = range (L j) ∨ Disjoint (range (L i)) (range (L j))) := by
  classical
  choose L HL using fun i : p ⁻¹' {f 0} =>
    ExistsUnique.exists (cov.existsUnique_continuousMap_lifts
      (⟨f,hf.cont⟩ : C(ℝ,S)) 0 i.val i.property)
  have proj (i : p ⁻¹' {f 0}) (t : ℝ) : p (L i t) = f t := congrFun (HL i).2 t
  refine ⟨L,fun i => (HL i).1,proj,?_,fun i j =>
    hf.lift_ranges_equal_or_disjoint cov (L i).continuous (L j).continuous (proj i) (proj j)⟩
  ext z
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨w,⟨wz,wp⟩,_⟩ := cov.existsUnique_continuousMap_lifts
      (⟨f,hf.cont⟩ : C(ℝ,S)) t z ht.symm
    let i : p ⁻¹' {f 0} := ⟨w 0,congrFun wp 0⟩
    have eq : (L i : ℝ → T) = w := cov.eq_of_comp_eq (L i).continuous w.continuous
      ((HL i).2.trans wp.symm) 0 (HL i).1
    exact mem_iUnion.mpr ⟨i,t,(congrFun eq t).trans wz⟩
  · intro hz
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hz
    exact ⟨t,(proj i t).symm⟩

/-- Local lifting along a short embedded interval of the base circle:
if a lifted point approaches a prescribed fiber point in an evenly
covered chart, an integer translate of that short interval passes
through the fiber point itself. -/
theorem _root_.Surface.Curves.Simple.lift_local_interval_uniform (hf : Simple f) (cov : IsCoveringMap p)
    {z : T} {s : ℝ} (eq : p z = f s)
    {U : Set ℝ} (uo : IsOpen U) (su : s ∈ U) :
    ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ (u : ℝ → T), Continuous u → (∀ t, p (u t) = f t) →
      ∀ t, u t ∈ W → ∃ r ∈ U, ∃ n : ℤ, t = r+n ∧ u (s+n) = z := by
  obtain ⟨e,ze,pe⟩ := cov.isLocalHomeomorph z
  have fs : f s ∈ e.target := eq ▸ (pe ▸ e.map_source ze)
  have nb := inter_mem (uo.mem_nhds su) (hf.cont.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds fs))
  obtain ⟨d,dp,ds⟩ := Metric.mem_nhds_iff.mp nb
  let J := Ioo (s-d) (s+d)
  have js : s ∈ J := ⟨by linarith,by linarith⟩
  have ju : J ⊆ U := by
    intro r hr
    exact (ds (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; exact ⟨by linarith [hr.1],by linarith [hr.2]⟩)).1
  have jt : MapsTo f J e.target := by
    intro r hr
    exact (ds (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; exact ⟨by linarith [hr.1],by linarith [hr.2]⟩)).2
  obtain ⟨V,vo,ve⟩ := isOpen_induced_iff.mp (hf.cover.isOpenMap J isOpen_Ioo)
  let W := e.source ∩ p ⁻¹' V
  have wo : IsOpen W := e.open_source.inter (vo.preimage cov.continuous)
  have zv : p z ∈ V := by
    rw [eq]
    change rangeFactorization f s ∈ Subtype.val ⁻¹' V
    rw [ve]
    exact mem_image_of_mem _ js
  refine ⟨W,wo,⟨ze,zv⟩,?_⟩
  intro u cu proj t ht
  have tv : rangeFactorization f t ∈ Subtype.val ⁻¹' V := by
    change f t ∈ V
    rw [← proj]
    exact ht.2
  obtain ⟨r,rj,rt⟩ := ve ▸ tv
  have same : f t = f r := (congrArg Subtype.val rt).symm
  obtain ⟨n,tn⟩ := hf.inj t r same
  let A : J → T := fun w => u (w.val+n)
  let B : J → T := fun w => e.symm (f w.val)
  have ca : Continuous A := cu.comp (continuous_subtypeVal.add continuous_const)
  have cb : Continuous B := e.continuousOn_symm.comp_continuous (hf.cont.comp continuous_subtypeVal) (fun w => jt w.property)
  have pp (w : J) : p (A w) = p (B w) := by
    change p (u (w.val+n)) = p (e.symm (f w.val))
    rw [proj,pe,e.right_inv (jt w.property)]
    simpa using (hf.period.zsmul n) w.val
  have er : A ⟨r,rj⟩ = B ⟨r,rj⟩ := by
    change u (r+n) = e.symm (f r)
    rw [← tn,← same,← proj t,pe,e.left_inv ht.1]
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have h := cov.eq_of_comp_eq ca cb (funext pp) ⟨r,rj⟩ er
  have h' := congrFun h (⟨s,js⟩ : J)
  change u (s+n) = e.symm (f s) at h'
  rw [← eq,pe,e.left_inv ze] at h'
  exact ⟨r,ju rj,n,tn,h'⟩

theorem _root_.Surface.Curves.Simple.lift_local_interval (hf : Simple f) (cov : IsCoveringMap p)
    (cu : Continuous u) (proj : ∀ t, p (u t) = f t)
    {z : T} {s : ℝ} (eq : p z = f s)
    {U : Set ℝ} (uo : IsOpen U) (su : s ∈ U) :
    ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ t, u t ∈ W → ∃ r ∈ U, ∃ n : ℤ, t = r+n ∧ u (s+n) = z := by
  obtain ⟨W,wo,zw,step⟩ := hf.lift_local_interval_uniform cov eq uo su
  exact ⟨W,wo,zw,step u cu proj⟩

/-- Every lifted trace of an embedded circle is closed, regardless
of whether its parameter is periodic or injective. -/
theorem _root_.Surface.Curves.Simple.lift_closed_range (hf : Simple f) (cov : IsCoveringMap p)
    (cu : Continuous u) (proj : ∀ t, p (u t) = f t) :
    IsClosed (range u) := by
  apply isClosed_of_closure_subset
  intro z hz
  have compact : IsCompact (range f) :=
    isCompact_iff_compactSpace.mpr hf.circle.some.symm.compactSpace
  have sub : range u ⊆ p ⁻¹' range f := by rintro _ ⟨t,rfl⟩; exact ⟨t,(proj t).symm⟩
  have mem := (closure_minimal sub (compact.isClosed.preimage cov.continuous)) hz
  obtain ⟨s,hs⟩ := mem
  obtain ⟨W,wo,zw,step⟩ := hf.lift_local_interval cov cu proj hs.symm isOpen_univ (mem_univ _)
  obtain ⟨_,wt,⟨t,rfl⟩⟩ := mem_closure_iff.mp hz W wo zw
  obtain ⟨r,_,n,_,eq⟩ := step t wt
  exact ⟨s+n,eq⟩

/-- A nonperiodic lift of a simple closed curve is a closed embedded
line if it is injective. No geometric straightening is required. -/
theorem _root_.Surface.Curves.Simple.lift_closed_embedding (hf : Simple f) (cov : IsCoveringMap p)
    (cu : Continuous u) (proj : ∀ t, p (u t) = f t) (inj : Injective u) :
    IsClosedEmbedding u := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap cu inj
  intro A ac
  apply isClosed_of_closure_subset
  intro z hz
  have cl := hf.lift_closed_range cov cu proj
  obtain ⟨s,rfl⟩ := closure_minimal (image_subset_range u A) cl hz
  by_contra h
  have sa : s ∈ Aᶜ := fun ha => h (mem_image_of_mem _ ha)
  obtain ⟨W,wo,zw,step⟩ := hf.lift_local_interval cov cu proj (proj s) ac.isOpen_compl sa
  obtain ⟨_,wt,⟨t,ta,rfl⟩⟩ := mem_closure_iff.mp hz W wo zw
  obtain ⟨r,ra,n,tn,eq⟩ := step t wt
  have nn : (n:ℝ) = 0 := by have := inj eq; linarith
  rw [nn,add_zero] at tn
  exact ra (tn ▸ ta)

/-- A compact set upstairs contains only finitely many crossings of
the full inverse images of two compact transverse curves. This is
the finiteness needed for an innermost-disk minimization. -/
theorem finite_lifted_crossings [T2Space T] (cov : IsCoveringMap p)
    {C D : Set S} (cross : CrossesLocally C D)
    (cc : IsCompact C) (dc : IsCompact D) {B : Set T} (bc : IsCompact B) :
    (B ∩ (p ⁻¹' C ∩ p ⁻¹' D)).Finite := by
  have close : IsClosed (p ⁻¹' C ∩ p ⁻¹' D) :=
    (cc.isClosed.preimage cov.continuous).inter (dc.isClosed.preimage cov.continuous)
  have discrete : IsDiscrete (p ⁻¹' C ∩ p ⁻¹' D) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro z hz
    obtain ⟨e,ze,pe⟩ := cov.isLocalHomeomorph z
    obtain ⟨V,vo,ve⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp cross.discrete
      (p z) ⟨hz.1,hz.2⟩
    have vz : p z ∈ V := (show p z ∈ V ∩ (C ∩ D) by rw [ve]; exact mem_singleton _).1
    refine ⟨e.source ∩ p ⁻¹' V,e.open_source.inter (vo.preimage cov.continuous),
      Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨⟨ze,vz⟩,hz⟩)⟩
    rintro w ⟨⟨we,wv⟩,wc,wd⟩
    have same : p w ∈ V ∩ (C ∩ D) := ⟨wv,wc,wd⟩
    rw [ve,mem_singleton_iff] at same
    exact e.injOn we ze (by rwa [← pe])
  exact (bc.inter_right close).finite (discrete.mono inter_subset_right)


end Surface.Covering
end
