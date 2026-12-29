/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Covering.ProperExcursion
public import Foundations.SurfaceTopology.Bigon.InnermostCap

@[expose] public section
open HyperbolicSurface.Representatives Surface.Covering Surface.Separation Surface.Curves
/-! # Innermost compact crosscuts among all lifts of a simple curve -/
open Set Function Topology Surface Thurston Thurston.Sphere
open scoped unitInterval OnePoint
noncomputable section
namespace Surface.Bigon
open Pants

def planarLineArc (w : ℝ → ℂ) (a b : ℝ) (s : I) : Y :=
  (w (a+(b-a)*s.val) : Y)

theorem planarLineArc_cont {w : ℝ → ℂ} (cw : Continuous w) (a b : ℝ) :
    Continuous (planarLineArc w a b) :=
  OnePoint.continuous_coe.comp (cw.comp (continuous_const.add (continuous_const.mul continuous_subtypeVal)))

theorem planarLineArc_inj {w : ℝ → ℂ} (iw : Injective w) {a b : ℝ} (ab : a < b) :
    Injective (planarLineArc w a b) := by
  intro s t eq
  have h := iw (OnePoint.coe_injective eq)
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr ab.ne') (add_left_cancel h))

theorem planarLineArc_range {w : ℝ → ℂ} {a b : ℝ} (ab : a < b) :
    range (planarLineArc w a b) = OnePoint.some '' w '' Icc a b := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,⟨_,⟨by linarith [mul_nonneg (sub_nonneg.mpr ab.le) s.property.1],
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr ab.le) s.property.2]⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
    let t : I := ⟨(s-a)/(b-a),div_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr ab.le),
      (div_le_one (sub_pos.mpr ab)).mpr (sub_le_sub_right hs.2 _)⟩
    refine ⟨t,?_⟩
    unfold planarLineArc
    congr 2
    change a + (b-a)*((s-a)/(b-a)) = s
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr ab.ne')]
    ring

theorem planarLineArc_zero (w : ℝ → ℂ) (a b : ℝ) : planarLineArc w a b 0 = (w a : Y) := by simp [planarLineArc]
theorem planarLineArc_one (w : ℝ → ℂ) (a b : ℝ) : planarLineArc w a b 1 = (w b : Y) := by simp [planarLineArc]

theorem compact_preimage_closure {U : Set Y} (noInf : (∞:Y) ∉ closure U) :
    IsCompact (OnePoint.some ⁻¹' closure U : Set ℂ) := by
  apply OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr
  rw [image_preimage_eq_of_subset]
  · exact isClosed_closure.isCompact
  · intro z hz
    exact OnePoint.ne_infty_iff_exists.mp (fun e => noInf (e ▸ hz))

theorem coe_frontier_preimage (U : Set Y) :
    frontier (OnePoint.some ⁻¹' U : Set ℂ) = OnePoint.some ⁻¹' frontier U := by
  rw [frontier,frontier,← OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
    OnePoint.continuous_coe,← OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_interior_eq_interior_preimage
    OnePoint.continuous_coe]
  rfl

theorem finite_line_mem' {u : ℝ → ℂ} {z : ℂ} : (z:Y) ∈ range (OnePoint.map u) ↔ z ∈ range u := by
  constructor
  · rintro ⟨t,e⟩
    induction t using OnePoint.rec
    · exact (OnePoint.coe_ne_infty _ e.symm).elim
    · exact ⟨_,OnePoint.coe_injective e⟩
  · rintro ⟨t,rfl⟩; exact ⟨(t:OnePoint ℝ),rfl⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] {π : ℂ → S} {f g : ℝ → S}

/-- Active corners of a cap, measured in the plane rather than by a
possibly infinite collection of parametrizations of lifted traces. -/
private def active (π : ℂ → S) (f g : ℝ → S) (U : Set Y) : Set ℂ :=
  {x | π x ∈ range g ∧ ∃ (w : ℝ → ℂ), Continuous w ∧
    (∀ t, π (w t) = f t) ∧ ∃ a b, a < b ∧ w a = x ∧
    ∀ t ∈ Ioo a b, (w t : Y) ∈ U}

omit [TopologicalSpace S] [T2Space S] in
private theorem active_mono {U V : Set Y} (sub : U ⊆ V) :
    active π f g U ⊆ active π f g V := by
  rintro x ⟨xg,w,cw,pw,a,b,ab,wa,mid⟩
  exact ⟨xg,w,cw,pw,a,b,ab,wa,fun t ht => sub (mid t ht)⟩

private theorem active_finite (cov : IsCoveringMap π) (hf : Simple f) (hg : Simple g)
    (cross : CrossesLocally (range f) (range g)) {U : Set Y} (noInf : (∞:Y) ∉ closure U) :
    (active π f g U).Finite := by
  have fc := isCompact_iff_compactSpace.mpr hf.circle.some.symm.compactSpace
  have gc := isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace
  apply (finite_lifted_crossings cov cross fc gc (compact_preimage_closure noInf)).subset
  rintro x ⟨xg,w,cw,pw,a,b,ab,wa,mid⟩
  refine ⟨?_,⟨a,(pw a).symm.trans (congrArg π wa)⟩,xg⟩
  have xmem : (x:Y) ∈ closure ((OnePoint.some ∘ w) '' Ioo a b) := by
    rw [← wa]
    apply image_closure_subset_closure_image (OnePoint.continuous_coe.comp cw)
    exact mem_image_of_mem _ (by rw [closure_Ioo ab.ne]; exact ⟨le_rfl,ab.le⟩)
  exact closure_mono (by rintro _ ⟨t,ht,rfl⟩; exact mid t ht) xmem

omit [T2Space S] in
private theorem excursion_endpoint {v u w : ℝ → ℂ} (cov : IsCoveringMap π)
    (hf : Simple f) (cu : Continuous u) (cw : Continuous w)
    (pu : ∀ t, π (u t) = f t) (pw : ∀ t, π (w t) = f t)
    {a b : ℝ} (ab : a < b) {U V : Set Y} {p : Y}
    (cut : SphereCut (range (OnePoint.map v)) p (range (planarLineArc u a b)) U V)
    (h0 : (u a : Y) ∈ range (OnePoint.map v))
    (h1 : (u b : Y) ∈ range (OnePoint.map v))
    {s t : ℝ} (st : s < t) (hs : (w s : Y) ∈ frontier U)
    (mid : ∀ r ∈ Ioo s t, (w r : Y) ∈ U) :
    (w s : Y) ∈ range (OnePoint.map v) := by
  rcases cut.edges.subset (Or.inl hs) with h|h
  · exact h
  · rw [planarLineArc_range ab] at h
    obtain ⟨_,⟨r,hr,rfl⟩,eq⟩ := h
    have equ : u r = w s := OnePoint.coe_injective eq
    by_cases ra : r = a
    · exact eq ▸ (ra.symm ▸ h0)
    by_cases rb : r = b
    · exact eq ▸ (rb.symm ▸ h1)
    obtain ⟨n,hn⟩ := hf.lifts_translate cov cu cw pu pw equ
    obtain ⟨m,hm⟩ := hf.inj r s ((pu r).symm.trans ((congrArg π equ).trans (pw s)))
    -- The translation can be specified at this very meeting.
    have trans : ∀ z, u (z+m) = w z := by
      have equ' : (fun z : ℝ => u (z+m)) = w := cov.eq_of_comp_eq
        (cu.comp (continuous_id.add continuous_const)) cw
        (funext fun z => (pu _).trans ((by simpa using (hf.period.zsmul m) z : f (z+m) = f z).trans (pw z).symm))
        s (by rwa [← hm])
      exact congrFun equ'
    obtain ⟨z,sz,zt⟩ := exists_between (lt_min st (show s < b-m by linarith [hr.2.lt_of_ne rb]))
    have zh : z+m ∈ Icc a b := ⟨by linarith [hr.1],by linarith [zt.trans_le (min_le_right _ _)]⟩
    have mem : (w z : Y) ∈ range (planarLineArc u a b) := by
      rw [planarLineArc_range ab,← trans]
      exact ⟨_,⟨_,zh,rfl⟩,rfl⟩
    exact ((cut.cover.subset (Or.inl (mid z ⟨sz,zt.trans_le (min_le_left _ _)⟩))).2 mem).elim


omit [T2Space S] in
private theorem excursion_endpoint_right {v u w : ℝ → ℂ} (cov : IsCoveringMap π)
    (hf : Simple f) (cu : Continuous u) (cw : Continuous w)
    (pu : ∀ t, π (u t) = f t) (pw : ∀ t, π (w t) = f t)
    {a b : ℝ} (ab : a < b) {U V : Set Y} {p : Y}
    (cut : SphereCut (range (OnePoint.map v)) p (range (planarLineArc u a b)) U V)
    (h0 : (u a : Y) ∈ range (OnePoint.map v))
    (h1 : (u b : Y) ∈ range (OnePoint.map v))
    {s t : ℝ} (st : s < t) (hs : (w t : Y) ∈ frontier U)
    (mid : ∀ r ∈ Ioo s t, (w r : Y) ∈ U) :
    (w t : Y) ∈ range (OnePoint.map v) := by
  rcases cut.edges.subset (Or.inl hs) with h|h
  · exact h
  · rw [planarLineArc_range ab] at h
    obtain ⟨_,⟨r,hr,rfl⟩,eq⟩ := h
    have equ : u r = w t := OnePoint.coe_injective eq
    by_cases ra : r = a
    · exact eq ▸ (ra.symm ▸ h0)
    by_cases rb : r = b
    · exact eq ▸ (rb.symm ▸ h1)
    obtain ⟨n,hn⟩ := hf.lifts_translate cov cu cw pu pw equ
    obtain ⟨m,hm⟩ := hf.inj r t ((pu r).symm.trans ((congrArg π equ).trans (pw t)))
    -- The translation can be specified at this very meeting.
    have trans : ∀ z, u (z+m) = w z := by
      have equ' : (fun z : ℝ => u (z+m)) = w := cov.eq_of_comp_eq
        (cu.comp (continuous_id.add continuous_const)) cw
        (funext fun z => (pu _).trans ((by simpa using (hf.period.zsmul m) z : f (z+m) = f z).trans (pw z).symm))
        t (by rwa [← hm])
      exact congrFun equ'
    obtain ⟨z,zs,zt⟩ := exists_between (max_lt st (show a-m < t by linarith [hr.1.lt_of_ne (Ne.symm ra)]))
    have zh : z+m ∈ Icc a b := ⟨by linarith [lt_of_le_of_lt (le_max_right s (a-m)) zs],by linarith [hr.2]⟩
    have mem : (w z : Y) ∈ range (planarLineArc u a b) := by
      rw [planarLineArc_range ab,← trans]
      exact ⟨_,⟨_,zh,rfl⟩,rfl⟩
    exact ((cut.cover.subset (Or.inl (mid z ⟨(le_max_left _ _).trans_lt zs,zt⟩))).2 mem).elim

/-- Select a compact crosscut cap whose interior misses the full
inverse image of the first simple curve, not only its initial lift.
The descent measure is the finite set of active crossing points. -/
theorem planar_innermost_cap (cov : IsCoveringMap π) (hf : Simple f) (hg : Simple g)
    (cross : CrossesLocally (range f) (range g))
    (inj : ∀ w : ℝ → ℂ, Continuous w → (∀ t, π (w t) = f t) → Injective w)
    {v : ℝ → ℂ} (hv : IsClosedEmbedding v) (pv : ∀ t, π (v t) = g t)
    {u : ℝ → ℂ} (cu : Continuous u) (pu : ∀ t, π (u t) = f t)
    {a b : ℝ} (ab : a < b) (ad : u a ∈ range v) (bd : u b ∈ range v)
    (arcGap : ∀ r ∈ Ioo a b, u r ∉ range v)
    {p : Y} (hp : p ∈ (range (OnePoint.map v))ᶜ) {U V : Set Y}
    (cut : SphereCut (range (OnePoint.map v)) p (range (planarLineArc u a b)) U V)
    (compact : (∞:Y) ∉ closure U) :
    ∃ (w : ℝ → ℂ) (s t : ℝ) (A B : Set Y), Continuous w ∧ (∀ t, π (w t) = f t) ∧
      s < t ∧ w s ∈ range v ∧ w t ∈ range v ∧
      (∀ r ∈ Ioo s t, w r ∉ range v) ∧
      SphereCut (range (OnePoint.map v)) p (range (planarLineArc w s t)) A B ∧ A ⊆ U ∧
      Disjoint (OnePoint.some ⁻¹' A : Set ℂ) (π ⁻¹' range f) := by
  classical
  let good (n : ℕ) := ∃ (w : ℝ → ℂ) (s t : ℝ) (A B : Set Y), Continuous w ∧
    (∀ t, π (w t) = f t) ∧ s < t ∧ w s ∈ range v ∧ w t ∈ range v ∧
    (∀ r ∈ Ioo s t, w r ∉ range v) ∧
    SphereCut (range (OnePoint.map v)) p (range (planarLineArc w s t)) A B ∧ A ⊆ U ∧
    (active π f g A).ncard = n
  have ex : ∃ n, good n := ⟨_,u,a,b,U,V,cu,pu,ab,ad,bd,arcGap,cut,Subset.rfl,rfl⟩
  obtain ⟨w,s,t,A,B,cw,pw,st,sd,td,wgap,k,sub,num⟩ := Nat.find_spec ex
  refine ⟨w,s,t,A,B,cw,pw,st,sd,td,wgap,k,sub,?_⟩
  by_contra no
  obtain ⟨x,ha,hf'⟩ := not_disjoint_iff.mp no
  obtain ⟨r,hr⟩ := hf'
  obtain ⟨W,⟨wx,wp⟩,_⟩ := cov.existsUnique_continuousMap_lifts (⟨f,hf.cont⟩ : C(ℝ,S)) r x hr.symm
  let l : ℝ → ℂ := W
  have cl : Continuous l := W.continuous
  have pl (r : ℝ) : π (l r) = f r := congrFun wp r
  have xl : l r ∈ OnePoint.some ⁻¹' A := by change W r ∈ _; rw [wx]; exact ha
  have nc : (∞:Y) ∉ closure A := fun h => compact (closure_mono sub h)
  have cp : IsCompact (closure (OnePoint.some ⁻¹' A : Set ℂ)) := by
    rw [← OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe]
    exact compact_preimage_closure nc
  have emb := hf.lift_closed_embedding cov cl pl (inj l cl pl)
  obtain ⟨i,j,ir,rj,hi,hj,gap⟩ := proper_line_excursion emb
    (k.open_left.preimage OnePoint.continuous_coe) cp xl
  rw [coe_frontier_preimage] at hi hj
  have ij := ir.trans rj
  have l0 : (l i : Y) ∈ range (OnePoint.map v) := excursion_endpoint cov hf cw cl pw pl st k
    (finite_line_mem'.mpr sd) (finite_line_mem'.mpr td) ij hi gap
  have l1 : (l j : Y) ∈ range (OnePoint.map v) := excursion_endpoint_right cov hf cw cl pw pl st k
    (finite_line_mem'.mpr sd) (finite_line_mem'.mpr td) ij hj gap
  have mid (z : I) (z0 : 0 < z.val) (z1 : z.val < 1) : planarLineArc l i j z ∈ A := by
    apply gap
    exact ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ij) z0),
      by linarith [mul_lt_of_lt_one_right (sub_pos.mpr ij) z1]⟩
  have mid' (z : I) (z0 : 0 < z.val) (z1 : z.val < 1) : planarLineArc l i j z ∈ side (range (OnePoint.map v)) p :=
    (k.cover.subset (Or.inl (mid z z0 z1))).1
  have e0 : planarLineArc l i j 0 ∈ range (OnePoint.map v) := by rwa [planarLineArc_zero]
  have e1 : planarLineArc l i j 1 ∈ range (OnePoint.map v) := by rwa [planarLineArc_one]
  obtain ⟨C,D,h⟩ := sphere_crosscut (proper_line_jordan hv) hp (planarLineArc_cont cl i j)
    (planarLineArc_inj (inj l cl pl) ij) e0 e1 mid'
  obtain ⟨E,F,h',ea⟩ : ∃ E F, SphereCut (range (OnePoint.map v)) p (range (planarLineArc l i j)) E F ∧ E ⊆ A := by
    rcases k.nested e0 e1 mid h with he|he
    · exact ⟨C,D,h,he⟩
    · exact ⟨D,C,h.swap,he⟩
  have strict : active π f g E ⊂ active π f g A := by
    refine (ssubset_iff_of_subset (active_mono ea)).mpr ⟨l i,?_,?_⟩
    · obtain ⟨z,hz⟩ := finite_line_mem'.mp l0
      exact ⟨⟨z,(pv z).symm.trans (congrArg π hz)⟩,l,cl,pl,i,j,ij,rfl,gap⟩
    · rintro ⟨_,q,cq,pq,c,d,cd,qc,ent⟩
      obtain ⟨n,eq⟩ := hf.lifts_translate cov cl cq pl pq qc.symm
      -- The parametrizations differ by an integer translation. Use
      -- injectivity to identify the starting time of the excursion.
      have ci : c+n = i := (inj l cl pl) ((eq c).trans qc)
      obtain ⟨y,cy,yd⟩ := exists_between (lt_min cd (show c < j-n by linarith))
      have hy : y+n ∈ Icc i j := ⟨by linarith,by linarith [yd.trans_le (min_le_right _ _)]⟩
      have hit : (q y : Y) ∈ range (planarLineArc l i j) := by
        rw [planarLineArc_range ij,← eq]
        exact ⟨_,⟨_,hy,rfl⟩,rfl⟩
      exact (h'.cover.subset (Or.inl (ent y ⟨cy,yd.trans_le (min_le_left _ _)⟩))).2 hit
  have lgap (r : ℝ) (hr : r ∈ Ioo i j) : l r ∉ range v := fun h =>
    side_sub _ _ (k.cover.subset (Or.inl (gap r hr))).1 (finite_line_mem'.mpr h)
  have lower : Nat.find ex ≤ (active π f g E).ncard :=
    Nat.find_min' ex ⟨l,i,j,E,F,cl,pl,ij,finite_line_mem'.mp l0,finite_line_mem'.mp l1,lgap,h',ea.trans sub,rfl⟩
  exact (ncard_lt_ncard strict (active_finite cov hf hg cross nc)).not_ge (num.symm ▸ lower)

end Surface.Bigon
end
