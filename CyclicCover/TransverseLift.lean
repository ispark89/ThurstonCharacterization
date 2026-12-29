/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import CyclicCover.CyclicTopology
@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Surface.Covering
open Set Function Topology
noncomputable section
namespace Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] {p : ℂ → S}

omit [T2Space S] in
/-- A projected extension lifts relative to the entire prescribed subarc. -/
theorem lift_relative_arc (cov : IsCoveringMap p) {g : ℝ → S} (hg : Simple g)
    {a : ℝ → ℂ} (ca : Continuous a) {ε : ℝ} (pos : 0 < ε)
    (agree : EqOn (p ∘ a) g (Icc (-ε) ε)) :
    ∃ w : ℝ → ℂ, Continuous w ∧ (∀ t, p (w t) = g t) ∧ EqOn w a (Icc (-ε) ε) := by
  have z : (0:ℝ) ∈ Icc (-ε) ε := ⟨by linarith,pos.le⟩
  obtain ⟨W,⟨w0,wp⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (⟨g,hg.cont⟩ : C(ℝ,S)) 0 (a 0) (agree z)
  have proj (t : ℝ) : p (W t) = g t := congrFun wp t
  refine ⟨W,W.continuous,proj,?_⟩
  have : PreconnectedSpace (Icc (-ε) ε) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have e := cov.eq_of_comp_eq (W.continuous.comp
    (continuous_subtypeVal : Continuous (Subtype.val : Icc (-ε) ε → ℝ)))
    (ca.comp continuous_subtypeVal)
    (funext fun t => (proj t).trans (agree t.property).symm) ⟨0,z⟩ w0
  exact fun t ht => congrFun e ⟨t,ht⟩

/-- A single intersection on the lifted axis rules out coincident translates.
Only the lifted traces need to intersect once. -/
theorem Simple.transverse_family (cov : IsCoveringMap p) {g : ℝ → S} (hg : Simple g)
    {w : ℝ → ℂ} (cw : Continuous w) (pw : ∀ t, p (w t) = g t)
    {u : ℝ → ℂ} (center : w 0 = u 0) (single : ∀ t, u t ∈ range w → t = 0)
    (d : ℂ ≃ₜ ℂ) (over : ∀ x, p (d x) = p x) (step : ∀ t, d (u t) = u (t+1)) :
    let L := fun i : ℤ => (d^i) '' range w
    Pairwise (fun i j => Disjoint (L i) (L j)) ∧ LocallyFinite L ∧
    (∀ i t, u t ∈ L i ↔ t = i) := by
  intro L
  let v (i : ℤ) := (d^i : ℂ ≃ₜ ℂ) ∘ w
  have cv (i : ℤ) : Continuous (v i) := (d^i).continuous.comp cw
  have pv (i : ℤ) (t : ℝ) : p (v i t) = g t :=
    (deck_zpow_over d over i _).trans (pw t)
  have eq (i : ℤ) : L i = range (v i) := (range_comp _ _).symm
  have hit (i : ℤ) (t : ℝ) : u t ∈ L i ↔ t = i := by
    constructor
    · rintro ⟨x,hx,e⟩
      have a : u (t-i) ∈ range w := by
        have b := deck_zpow_step d step (-i) t
        rw [Int.cast_neg,← sub_eq_add_neg,← e,zpow_neg,Homeomorph.inv_apply,
          Homeomorph.symm_apply_apply] at b
        exact b ▸ hx
      exact sub_eq_zero.mp (single _ a)
    · rintro rfl
      exact ⟨u 0,⟨0,center⟩,by simpa using deck_zpow_step d step i 0⟩
  have inj : Injective L := by
    intro i j e
    have a := (hit j i).mp (e ▸ (hit i i).mpr rfl)
    exact_mod_cast a
  refine ⟨?_,?_,hit⟩
  · intro i j ne
    rw [eq,eq]
    apply (hg.lift_ranges_equal_or_disjoint cov (cv i) (cv j) (pv i) (pv j)).resolve_left
    exact fun e => ne (inj ((eq i).trans (e.trans (eq j).symm)))
  · intro x
    obtain ⟨K,kc,kn⟩ := exists_compact_mem_nhds x
    refine ⟨K,kn,Set.Finite.of_finite_image ?_ inj.injOn⟩
    apply (hg.finite_lift_traces cov v cv pv kc).subset
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨⟨i,(eq i).symm⟩,hi⟩

/-- A transverse lift hitting a proper line in only one point cannot close:
half a minimal period would pair the opposite sides of the crossing. -/
theorem Simple.transverse_injective (cov : IsCoveringMap p) {g : ℝ → S} (hg : Simple g)
    {w : ℝ → ℂ} (cw : Continuous w) (pw : ∀ t, p (w t) = g t)
    {u : ℝ → ℂ} (hu : IsClosedEmbedding u) (center : w 0 = u 0)
    (single : ∀ t, u t ∈ range w → t = 0)
    (cross : CrossesLocally (range g) (p '' range u)) : Injective w := by
  obtain ⟨F,cf,fo,z,_,_⟩ := proper_line_signed_coordinate hu
  have z0 : F (w 0) = 0 := (z _).mp ⟨0,center.symm⟩
  have signs := surface_lift_crossing_sign cov.isLocalHomeomorph hg cross cw pw cf fo
    (fun x e => mem_image_of_mem p ((z x).mpr e)) z0
  have period {s t : ℝ} (e : w s = w t) :
      ∃ n : ℤ, s = t+n ∧ Periodic w (n:ℝ) := by
    obtain ⟨n,hn⟩ := hg.inj s t ((pw s).symm.trans ((congrArg p e).trans (pw t)))
    refine ⟨n,hn,?_⟩
    have eq : w ∘ (fun r : ℝ => r+n) = w := by
      apply cov.eq_of_comp_eq (cw.comp (continuous_id.add continuous_const)) cw _ t
      · simpa [hn] using e
      · ext r
        simp only [comp_apply,pw,Pi.add_apply,id_eq]
        simpa only [zsmul_eq_mul,mul_one] using hg.period.zsmul n r
    exact fun r => congrFun eq r
  intro s t e
  by_contra ne
  obtain ⟨n,hn,hper⟩ := period e
  have nz : n ≠ 0 := by intro h; simp [h] at hn; exact ne hn
  let P := fun i : ℤ => 0 < i ∧ Periodic w (i:ℝ)
  have pos : ∃ i, P i := by
    rcases nz.lt_or_gt with a|a
    · exact ⟨-n,by omega,by simpa using hper.neg⟩
    · exact ⟨n,a,hper⟩
  obtain ⟨m,⟨mp,pm⟩,least⟩ := Int.exists_least_of_bdd (P:=P) ⟨0,fun _ h => h.1.le⟩ pos
  have mr : (0:ℝ) < m := by exact_mod_cast mp
  have only (r : ℝ) (lo : -(m:ℝ) < r) (hi : r < m) (hr : F (w r) = 0) : r = 0 := by
    obtain ⟨a,ha⟩ := (z _).mpr hr
    have az := single a ⟨r,ha.symm⟩
    obtain ⟨k,hk,pk⟩ := period (show w r = w 0 by rw [center,← ha,az])
    simp only [zero_add] at hk
    rcases lt_trichotomy k 0 with l|l|l
    · have h := least (-k) ⟨by omega,by simpa using pk.neg⟩
      have : (m:ℝ) ≤ -k := by exact_mod_cast h
      linarith
    · simpa [l] using hk
    · have : (m:ℝ) ≤ k := by exact_mod_cast least k ⟨l,pk⟩
      linarith
  have half : w (-(m:ℝ)/2) = w ((m:ℝ)/2) := by
    simpa only [show -(m:ℝ)/2 + m = (m:ℝ)/2 by ring] using (pm (-(m:ℝ)/2)).symm
  have off : ∀ x ∈ ({w ((m:ℝ)/2)} : Set ℂ), F x ≠ 0 := by
    rintro _ rfl h
    linarith [only ((m:ℝ)/2) (by linarith) (by linarith) h]
  obtain ⟨r,hr,ne',zero⟩ := surface_paired_interior cf cw isPreconnected_singleton off
    (show w (-(m:ℝ)/2) ∈ _ from half) (mem_singleton _) ⟨by linarith,by linarith⟩ z0 signs
  exact ne' (only r (by linarith [hr.1]) (by linarith [hr.2]) zero).symm

/-- Extension criterion using a transverse simple curve on the base.
The single-hit condition concerns the based lift, not all base intersections. -/
theorem extend_transverse_arc (cov : IsCoveringMap p)
    {u : ℝ → ℂ} (hu : IsClosedEmbedding u)
    (d : ℂ ≃ₜ ℂ) (over : ∀ x, p (d x) = p x) (step : ∀ t, d (u t) = u (t+1))
    {a : ℝ → ℂ} (ca : Continuous a) (az : a 0 = u 0) {ε : ℝ} (pos : 0 < ε)
    {g : ℝ → S} (hg : Simple g) (agree : EqOn (p ∘ a) g (Icc (-ε) ε))
    (cross : CrossesLocally (range g) (p '' range u))
    (once : ∀ w : ℝ → ℂ, Continuous w → (∀ t, p (w t) = g t) → w 0 = u 0 →
      ∀ t, u t ∈ range w → t = 0) :
    ∃ w : ℝ → ℂ, IsClosedEmbedding w ∧ EqOn w a (Icc (-ε) ε) ∧
      (∀ t, p (w t) = g t) ∧
      let L := fun i : ℤ => (d^i) '' range w
      Pairwise (fun i j => Disjoint (L i) (L j)) ∧ LocallyFinite L ∧
      (∀ i t, u t ∈ L i ↔ t = i) := by
  obtain ⟨w,cw,pw,rel⟩ := lift_relative_arc cov hg ca pos agree
  have center := (rel (show (0:ℝ) ∈ Icc (-ε) ε from ⟨by linarith,pos.le⟩)).trans az
  have one := once w cw pw center
  have inj := hg.transverse_injective cov cw pw hu center one cross
  exact ⟨w,hg.lift_closed_embedding cov cw pw inj,rel,pw,
    hg.transverse_family cov cw pw center one d over step⟩

/-- Every point is between two successive translates. The choice of
orientation of F is fixed by its sign along the lifted axis. -/
theorem between_successive (d : ℂ ≃ₜ ℂ) {u : ℝ → ℂ}
    (step : ∀ t, d (u t) = u (t+1)) {F : ℂ → ℝ} (cf : Continuous F)
    (left : ∀ t, t < 0 → F (u t) < 0) (right : ∀ t, 0 < t → 0 < F (u t))
    (lf : LocallyFinite fun i : ℤ => (d^i) '' (F ⁻¹' {0})) :
    let B := {x | 0 ≤ F x ∧ F (d.symm x) ≤ 0}
    (⋃ i : ℤ, (d^i) '' B) = univ := by
  intro B
  apply eq_univ_of_forall
  intro x
  let k := fun t : ℝ => (1-t) • u 0 + t • x
  have ck : Continuous k := by unfold k; fun_prop
  let K := k '' Icc (0:ℝ) 1
  have kc : IsCompact K := isCompact_Icc.image ck
  have con : IsPreconnected K := isPreconnected_Icc.image k ck.continuousOn
  have a : u 0 ∈ K := ⟨0,by norm_num,by simp [k]⟩
  have b : x ∈ K := ⟨1,by norm_num,by simp [k]⟩
  let A := {i : ℤ | ((d^i) '' (F ⁻¹' {0}) ∩ K).Nonempty}
  have fin : A.Finite := lf.finite_nonempty_inter_compact kc
  let G := fun (i : ℤ) (z : ℂ) => F ((d^(-i)) z)
  have cg (i : ℤ) : Continuous (G i) := cf.comp (d^(-i)).continuous
  have val (i : ℤ) : G i (u 0) = F (u (-(i:ℝ))) := by
    unfold G; rw [deck_zpow_step d step]; simp
  have hit (i : ℤ) (h : (0:ℝ) ∈ G i '' K) : i ∈ A := by
    obtain ⟨z,hz,eq⟩ := h
    exact ⟨z,⟨(d^(-i)) z,eq,by simp⟩,hz⟩
  obtain ⟨l,hl⟩ := fin.bddBelow
  obtain ⟨r,hr⟩ := fin.bddAbove
  have upper : ∃ r : ℤ, ∀ i : ℤ, 0 ≤ G i x → i ≤ r := by
    refine ⟨max r 0,fun i hi => ?_⟩
    by_cases pos : 0 < i
    · have h : G i (u 0) < 0 := by rw [val]; apply left; exact neg_neg_of_pos (by exact_mod_cast pos)
      exact le_max_of_le_left (hr (hit i (con.intermediate_value a b
        (cg i).continuousOn ⟨h.le,hi⟩)))
    · exact le_max_of_le_right (le_of_not_gt pos)
  have lower : ∃ i : ℤ, 0 ≤ G i x := by
    let i := min l 0 - 1
    refine ⟨i,?_⟩
    by_contra! neg
    have h : 0 < G i (u 0) := by
      rw [val]; apply right; apply neg_pos.mpr; exact_mod_cast (show i < 0 by unfold i; omega)
    have t : l ≤ i := hl (hit i (con.intermediate_value b a (cg i).continuousOn ⟨neg.le,h.le⟩))
    unfold i at t; omega
  obtain ⟨i,hi,top⟩ := Int.exists_greatest_of_bdd upper lower
  have next : G (i+1) x < 0 := lt_of_not_ge (fun h => by have := top (i+1) h; omega)
  refine mem_iUnion.mpr ⟨i,(d^(-i)) x,⟨hi,?_⟩,by simp⟩
  unfold G at next
  rw [neg_add_rev,zpow_add,Homeomorph.mul_apply,zpow_neg_one,Homeomorph.inv_apply] at next
  exact next.le

theorem orient_cut_side (cov : IsCoveringMap p) {f : ℝ → S} (hf : Simple f)
    {u w : ℝ → ℂ} (cu : Continuous u) (pu : ∀ t, p (u t) = f t)
    (hw : IsClosedEmbedding w) (hit : ∀ t, u t ∈ range w ↔ t = 0)
    (cross : CrossesLocally (range f) (p '' range w)) :
    ∃ F : ℂ → ℝ, Continuous F ∧ IsPreconnected (F ⁻¹' Ici 0) ∧ F ⁻¹' {0} = range w ∧
      (∀ t, t < 0 → F (u t) < 0) ∧ (∀ t, 0 < t → 0 < F (u t)) := by
  obtain ⟨F,cf,fo,z,neg,pos⟩ := proper_line_signed_coordinate hw
  have zero : F (u 0) = 0 := (z _).mp ((hit _).mpr rfl)
  have nz (t : ℝ) (ne : t ≠ 0) : F (u t) ≠ 0 :=
    fun e => ne ((hit _).mp ((z _).mpr e))
  have signs := surface_lift_crossing_sign cov.isLocalHomeomorph hf cross cu pu cf fo
    (fun x e => mem_image_of_mem p ((z x).mpr e)) zero
  have apart {a b : ℝ} (ha : a < 0) (hb : 0 < b) {H : Set ℂ}
      (conn : IsConnected H) (off : ∀ x ∈ H, F x ≠ 0) (l : u a ∈ H) (r : u b ∈ H) : False := by
    obtain ⟨t,_,ne,e⟩ := surface_paired_interior cf cu conn.2 off l r ⟨ha,hb⟩ zero signs
    exact nz t ne.symm e
  have opp {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
      (F (u a) < 0 ↔ 0 < F (u b)) := by
    constructor
    · intro h
      exact lt_of_not_ge fun e => apart ha hb neg (fun _ t => LT.lt.ne t) h
        (lt_of_le_of_ne e (nz b hb.ne'))
    · intro h
      exact lt_of_not_ge fun e => apart ha hb pos (fun _ t => LT.lt.ne' t)
        (lt_of_le_of_ne e (nz a ha.ne).symm) h
  rcases (nz 1 one_ne_zero).lt_or_gt with h|h
  · refine ⟨fun x => -F x,cf.neg,?_,?_,?_,?_⟩
    · have e : (fun x => -F x) ⁻¹' Ici 0 = closure (F ⁻¹' Iio 0) := by
        rw [← fo.preimage_closure_eq_closure_preimage cf,closure_Iio]
        ext x; simp
      rw [e]; exact neg.2.closure
    · ext x; simp [z]
    · intro t ht
      exact neg_neg_of_pos (lt_of_le_of_ne
        (le_of_not_gt (fun a => h.not_ge ((opp ht one_pos).mp a).le)) (nz t ht.ne).symm)
    · intro t ht
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (fun a =>
        h.not_ge ((opp neg_one_lt_zero one_pos).mp ((opp neg_one_lt_zero ht).mpr a)).le))
        (nz t ht.ne'))
  · exact ⟨F,cf,by
      rw [← closure_Ioi,fo.preimage_closure_eq_closure_preimage cf]
      exact pos.2.closure,by ext x; exact (z x).symm,fun _ ht => (opp ht one_pos).mpr h,
      fun _ ht => (opp neg_one_lt_zero ht).mp ((opp neg_one_lt_zero one_pos).mpr h)⟩

theorem orient_cut (cov : IsCoveringMap p) {f : ℝ → S} (hf : Simple f)
    {u w : ℝ → ℂ} (cu : Continuous u) (pu : ∀ t, p (u t) = f t)
    (hw : IsClosedEmbedding w) (hit : ∀ t, u t ∈ range w ↔ t = 0)
    (cross : CrossesLocally (range f) (p '' range w)) :
    ∃ F : ℂ → ℝ, Continuous F ∧ F ⁻¹' {0} = range w ∧
      (∀ t, t < 0 → F (u t) < 0) ∧ (∀ t, 0 < t → 0 < F (u t)) := by
  obtain ⟨F,c,_,z,l,r⟩ := orient_cut_side cov hf cu pu hw hit cross
  exact ⟨F,c,z,l,r⟩

/-- Combine the relative lifting criterion with planar separation. -/
theorem transverse_region_cover (cov : IsCoveringMap p)
    {f g : ℝ → S} (hf : Simple f) (hg : Simple g)
    {u : ℝ → ℂ} (cu : Continuous u) (pu : ∀ t, p (u t) = f t) (iu : Injective u)
    (d : ℂ ≃ₜ ℂ) (over : ∀ x, p (d x) = p x) (step : ∀ t, d (u t) = u (t+1))
    {a : ℝ → ℂ} (ca : Continuous a) (az : a 0 = u 0) {ε : ℝ} (pos : 0 < ε)
    (agree : EqOn (p ∘ a) g (Icc (-ε) ε))
    (cross : CrossesLocally (range f) (range g))
    (once : ∀ w : ℝ → ℂ, Continuous w → (∀ t, p (w t) = g t) → w 0 = u 0 →
      ∀ t, u t ∈ range w → t = 0) :
    ∃ (w : ℝ → ℂ) (F : ℂ → ℝ), IsClosedEmbedding w ∧ EqOn w a (Icc (-ε) ε) ∧
      Continuous F ∧ F ⁻¹' {0} = range w ∧
      Pairwise (fun i j : ℤ => Disjoint ((d^i) '' range w) ((d^j) '' range w)) ∧
      (let B := {x | 0 ≤ F x ∧ F (d.symm x) ≤ 0}
       IsClosed B ∧ u ⁻¹' B = Icc 0 1 ∧ (⋃ i : ℤ, (d^i) '' B) = univ) := by
  have rev : CrossesLocally (range g) (p '' range u) := by
    rw [← range_comp,show p ∘ u = f from funext pu]
    intro x hx
    obtain ⟨e,src,c,l,r⟩ := cross x ⟨hx.2,hx.1⟩
    let b := (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph
    refine ⟨e.trans b,⟨src,by simp [b]⟩,?_,r,l⟩
    simp [b,c]
  obtain ⟨w,hw,rel,pw,dis,lf,hit⟩ := extend_transverse_arc cov
    (hf.lift_closed_embedding cov cu pu iu) d over step ca az pos hg agree rev once
  have h0 : ∀ t, u t ∈ range w ↔ t = 0 := by simpa using hit 0
  obtain ⟨F,cf,z,l,r⟩ := orient_cut cov hf cu pu hw h0
    (by rw [← range_comp,show p ∘ w = g from funext pw]; exact cross)
  refine ⟨w,F,hw,rel,cf,z,dis,IsClosed.inter (isClosed_le continuous_const cf)
    (isClosed_le (cf.comp d.symm.continuous) continuous_const),?_,
    between_successive d step cf l r (by rw [z]; exact lf)⟩
  have zero : F (u 0) = 0 := by
    change u 0 ∈ F ⁻¹' {0}
    rw [z,h0]
  ext t
  change (0 ≤ F (u t) ∧ F (d.symm (u t)) ≤ 0) ↔ 0 ≤ t ∧ t ≤ 1
  have back : d.symm (u t) = u (t-1) := by
    apply d.injective; rw [d.apply_symm_apply,step,sub_add_cancel]
  rw [back]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨le_of_not_gt (fun a => h.not_gt (l t a)),
      le_of_not_gt (fun a => k.not_gt (r _ (sub_pos.mpr a)))⟩
  · rintro ⟨h,k⟩
    constructor
    · rcases h.eq_or_lt with e|e
      · rw [← e,zero]
      · exact (r _ e).le
    · rcases k.eq_or_lt with e|e
      · rw [e,sub_self,zero]
      · exact (l _ (sub_neg.mpr e)).le
end Surface.Curves
end
#print axioms Surface.Curves.extend_transverse_arc
#print axioms Surface.Curves.between_successive
#print axioms Surface.Curves.orient_cut
#print axioms Surface.Curves.transverse_region_cover
