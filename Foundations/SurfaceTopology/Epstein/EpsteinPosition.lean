/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPositionDisk
public import Foundations.SurfaceTopology.Epstein.EpsteinArcPair

/-! # Moving a bicollared circle into general position -/
@[expose] public section
open HyperbolicSurface.Representatives Surface.Annulus Surface.Bigon Surface.Disk
open Set Function Surface Thurston Topology Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein.Position
open Surface.Curves
variable {S : Type} [TopologicalSpace S] {D U A B : Set S} {x y z : S}


open Metric

/-- Omit a short interval containing no intersection with the target. -/
theorem short_window [T2Space S] {f : ℝ → S} (hf : Simple f) (cl : IsClosed D)
    (m : ¬ range f ⊆ D) :
    ∃ l r : ℝ, l < r ∧ InjOn f (Icc l r) ∧ range f ∩ D ⊆ f '' Ioo l r := by
  obtain ⟨_,⟨t,rfl⟩,h⟩ := not_subset.mp m
  obtain ⟨l,r,⟨lt,tr⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((cl.isOpen_compl.preimage hf.cont).mem_nhds (show t ∈ f ⁻¹' Dᶜ from h))
  obtain ⟨a,ta,ar⟩ := exists_between (lt_min tr (show t < t+1/2 by linarith))
  obtain ⟨b,lb,bt⟩ := exists_between (max_lt lt (show t-1/2 < t by linarith))
  refine ⟨a,b+1,by linarith [lt_min_iff.mp ar |>.2,max_lt_iff.mp lb |>.2],?_,?_⟩
  · intro x hx y hy e
    obtain ⟨n,hn⟩ := hf.inj x y e
    have lo : (-1:ℤ) < n := by
      exact_mod_cast (show (-1:ℝ) < n by linarith [hx.1,hy.2])
    have hi : n < 1 := by
      exact_mod_cast (show (n:ℝ) < 1 by linarith [hx.2,hy.1])
    rwa [show n = 0 by omega,Int.cast_zero,add_zero] at hn
  · rintro _ ⟨⟨v,rfl⟩,hd⟩
    obtain ⟨n,⟨nv,vn⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico (zero_lt_one : (0:ℝ) < 1) v a
    let u := v - n • (1:ℝ)
    have eq : f u = f v := (hf.period.zsmul n).sub_eq v
    change a ≤ u at nv
    change u < a + 1 at vn
    have safe {x : ℝ} (lo : b ≤ x) (hi : x ≤ a) : f x ∉ D :=
      s ⟨(max_lt_iff.mp lb).1.trans_le lo,hi.trans_lt (lt_min_iff.mp ar).1⟩
    refine ⟨u,⟨nv.lt_of_ne ?_,?_⟩,eq⟩
    · intro g
      exact safe (bt.trans ta).le le_rfl (by rwa [g,eq])
    · by_contra! ge
      exact safe (x := u-1) (by linarith) (by linarith) (by rwa [hf.period.sub_eq,eq])

theorem diameter :
    ∃ (p q : UnitDisk) (a : Path p q), Injective a ∧ ‖p.val‖ = 1 ∧ ‖q.val‖ = 1 ∧
      (∀ t ∈ Ioo (0:I) 1, ‖(a t).val‖ < 1) ∧ range a = {z : UnitDisk | z.val.im = 0} := by
  let f (t : I) : ℂ := ((2*t.val-1:ℝ) : ℂ)
  have bd (t : I) : f t ∈ UnitDisk := by
    rw [mem_closedBall_zero_iff]
    change ‖(((2*t.val-1:ℝ)) : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [t.property.1,t.property.2]
  let d (t : I) : UnitDisk := ⟨f t,bd t⟩
  have cd : Continuous d := (show Continuous f by unfold f; fun_prop).subtype_mk _
  let a : Path (d 0) (d 1) := ⟨⟨d,cd⟩,rfl,rfl⟩
  refine ⟨_,_,a,?_,by norm_num [d,f],by norm_num [d,f],?_,?_⟩
  · intro t u e
    have h : (f t).re = (f u).re := congrArg (fun z : UnitDisk => z.val.re) e
    simp only [f,Complex.ofReal_re] at h
    exact Subtype.ext (by linarith)
  · intro t ht
    change ‖(((2*t.val-1:ℝ)) : ℂ)‖ < 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [show 0 < t.val from ht.1,show t.val < 1 from ht.2]
  · apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      exact Complex.ofReal_im _
    · intro z h
      change z.val.im = 0 at h
      have b := abs_le.mp ((Complex.abs_re_le_norm z.val).trans
        (mem_closedBall_zero_iff.mp z.property))
      let t : I := ⟨(z.val.re+1)/2,by constructor <;> linarith [b.1,b.2]⟩
      refine ⟨t,Subtype.ext (Complex.ext ?_ ?_)⟩
      · change (f t).re = z.val.re
        simp [f,t]; ring
      · change (f t).im = z.val.im
        simp [f,h]

variable [T2Space S]

/-- A Jordan curve cannot be a proper subset of a second Jordan curve. -/
theorem not_subcircle {f : ℝ → S} (hf : Simple f) (j : Nonempty (D ≃ₜ Circle))
    (neq : range f ≠ D) : ¬ range f ⊆ D := by
  intro sub
  let g := walk j.some.symm
  have hg := walk_simple j.some.symm
  have rg : range g = D := walk_range _
  have no : ¬ range g ⊆ range f := by
    rw [rg]; exact fun h => neq (Subset.antisymm sub h)
  have cl := (isCompact_iff_compactSpace.mpr hf.circle.some.symm.compactSpace).isClosed
  obtain ⟨l,r,_,i,s⟩ := short_window hg cl no
  let k (t : Icc l r) := g t.val
  have ck : Continuous k := hg.cont.comp continuous_subtypeVal
  have ik : Injective k := fun p q h => Subtype.ext (i p.property q.property h)
  let e := (ck.isClosedEmbedding ik).isEmbedding.toHomeomorph
  have m (t) : f t ∈ range k := by
    obtain ⟨w,hw,eq⟩ := s (show f t ∈ range g ∩ range f from
      ⟨rg.symm.subset (sub (mem_range_self _)),mem_range_self _⟩)
    exact ⟨⟨w,Ioo_subset_Icc_self hw⟩,eq⟩
  let a (t : ℝ) : ℝ := (e.symm ⟨f t,m t⟩).val
  have ca : Continuous a := continuous_subtypeVal.comp
    (e.symm.continuous.comp (hf.cont.subtype_mk _))
  have a1 : a 1 = a 0 := by
    have h := hf.period 0
    rw [zero_add] at h
    exact congrArg Subtype.val (congrArg e.symm (Subtype.ext h))
  let F (t : ℝ) := a t - a (t+1/2)
  have c : Continuous F := ca.sub (ca.comp (continuous_id.add continuous_const))
  have e0 : F (1/2) = -F 0 := by
    unfold F
    rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num,zero_add,a1,neg_sub]
  have h : ∃ t : ℝ, F t = 0 := by
    rcases le_total (F 0) 0 with n|n
    · obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num)
        c.continuousOn (show 0 ∈ Icc (F 0) (F (1/2)) from ⟨n,by rw [e0]; exact neg_nonneg.mpr n⟩)
      exact ⟨t,ht⟩
    · obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1/2 by norm_num)
        c.continuousOn (show 0 ∈ Icc (F (1/2)) (F 0) from ⟨by rw [e0]; exact neg_nonpos.mpr n,n⟩)
      exact ⟨t,ht⟩
  obtain ⟨t,ht⟩ := h
  have eq : f t = f (t+1/2) := congrArg Subtype.val (e.symm.injective
    (Subtype.ext (show a t = a (t+1/2) from sub_eq_zero.mp ht)))
  obtain ⟨n,hn⟩ := hf.inj _ _ eq
  have h1 : -1 < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
  have h2 : n < 0 := by exact_mod_cast (show (n:ℝ) < 0 by linarith)
  omega

end Surface.Epstein.Position
namespace Surface.Epstein
open Surface.Curves
open _root_.Surface.Epstein.Position Metric

/-- A single disk inside the bicollar suffices. Its diameter contains
all meetings with the target, and a disk-supported isotopy replaces
this diameter by a transverse crosscut. -/
theorem transverse_position_rel {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {C D : Set S}
    (c : Bicollar C) (j : Nonempty (D ≃ₜ Circle)) (neq : C ≠ D)
    {P : Set S} (closed : IsClosed P) (avoid : Disjoint C P) :
    ∃ A : Set S, CurveIsotopic P C A ∧ CrossesLocally A D := by
  obtain ⟨b,ib,r⟩ := c
  let v (t : ℝ) := Circle.exp (2*Real.pi*t - Real.pi)
  let f (t : ℝ) := b (v t,0)
  have cv : Continuous v := Circle.exp.continuous.comp (by fun_prop)
  have hf : Simple f := by
    refine ⟨b.continuous.comp (cv.prodMk continuous_const),?_,?_⟩
    · intro t
      exact congrArg (fun z : Circle => b (z,0))
        (Circle.exp_eq_exp.mpr ⟨1,by simp; ring⟩)
    · intro s t h
      obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (show v s = v t from congrArg Prod.fst (ib h))
      refine ⟨n,mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
      linear_combination hn
  have rg : range f = C := by
    rw [← r]
    apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      exact ⟨v t,rfl⟩
    · rintro _ ⟨z,rfl⟩
      obtain ⟨t,rfl⟩ := Circle.exp_surjective z
      refine ⟨(t+Real.pi)/(2*Real.pi),?_⟩
      unfold f v
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne',add_sub_cancel_right]
  have cl := (isCompact_iff_compactSpace.mpr j.some.symm.compactSpace).isClosed
  obtain ⟨l,u,lu,ii,small⟩ := short_window hf cl (not_subcircle hf j (by rwa [rg]))
  let m := (u+l)/2
  let d := (u-l)/2
  have pos : 0 < d := by unfold d; linarith
  have left : l = m-d := by unfold m d; ring
  have right : u = m+d := by unfold m d; ring
  let s (z : UnitDisk) := m + d * z.val.re
  have bound (z : UnitDisk) : s z ∈ Icc l u := by
    have b := abs_le.mp ((Complex.abs_re_le_norm z.val).trans
      (mem_closedBall_zero_iff.mp z.property))
    unfold s
    rw [left,right]
    constructor <;> nlinarith [b.1,b.2]
  obtain ⟨U,V,_,ov,hu,hv,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0:ℝ)))
    (closed.isOpen_compl.preimage b.continuous)
    (by
      rintro ⟨z,t⟩ ⟨_,ht⟩
      change t = 0 at ht
      subst t
      exact disjoint_left.mp avoid (r.symm ▸ mem_range_self z))
  obtain ⟨δ,dp,boundV⟩ := Metric.isOpen_iff.mp ov 0 (hv (mem_singleton _))
  let ε := δ/2
  have ep := half_pos dp
  have nz : ε ≠ 0 := ep.ne'
  let F (z : UnitDisk) := b (v (s z),ε * z.val.im)
  have av : Disjoint (range F) P := by
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩
    apply sub (show (v (s z),ε * z.val.im) ∈ U ×ˢ V from ⟨hu (mem_univ _),boundV ?_⟩)
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_mul,abs_of_pos ep]
    exact (mul_le_of_le_one_right ep.le ((Complex.abs_im_le_norm z.val).trans
      (mem_closedBall_zero_iff.mp z.property))).trans_lt (half_lt_self dp)
  have cf : Continuous F := b.continuous.comp
    ((cv.comp (show Continuous s by unfold s; fun_prop)).prodMk
     (continuous_const.mul (Complex.continuous_im.comp continuous_subtypeVal)))
  have fi : Injective F := by
    intro z w h
    have g : (v (s z),ε * z.val.im) = (v (s w),ε * w.val.im) := ib h
    have eq : s z = s w := ii (bound z) (bound w)
      (congrArg (fun i : Circle => b (i,0)) (congrArg Prod.fst g))
    exact Subtype.ext (Complex.ext (mul_left_cancel₀ pos.ne' (add_left_cancel eq))
      (mul_left_cancel₀ nz (congrArg Prod.snd g)))
  obtain ⟨p,q,a,ia,hp,hq,oi,eq⟩ := Position.diameter
  refine replace_in_disk_rel j cf fi a ia hp hq oi ?_ ?_ av
  · rw [range_comp,eq,← r]
    apply Subset.antisymm
    · rintro _ ⟨⟨i,ei⟩,⟨z,rfl⟩⟩
      exact ⟨z,(mul_eq_zero.mp (show ε * z.val.im = 0 from (congrArg Prod.snd (ib ei)).symm)).resolve_left nz,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      change z.val.im = 0 at hz
      exact ⟨⟨v (s z),by unfold F; rw [hz,mul_zero]⟩,mem_range_self _⟩
  · rw [rg] at small
    intro x hx
    obtain ⟨t,ht,rfl⟩ := small hx
    let w := (t-m)/d
    have hw : ‖(w : ℂ)‖ < 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
      exact ⟨(lt_div_iff₀ pos).mpr (by linarith [ht.1]),(div_lt_iff₀ pos).mpr (by linarith [ht.2])⟩
    let z : UnitDisk := ⟨(w:ℂ),mem_closedBall_zero_iff.mpr hw.le⟩
    have sz : s z = t := by
      change m + d * (w : ℂ).re = t
      rw [Complex.ofReal_re,show w = (t-m)/d from rfl,mul_div_cancel₀ _ pos.ne']
      ring
    have ez : F z = f t := by
      unfold F f
      rw [sz,show z.val.im = 0 from Complex.ofReal_im w,mul_zero]
    rw [← ez]
    exact ((DiskRegion.of_homeomorph (cf.isClosedEmbedding fi).isEmbedding.toHomeomorph).interior_eq z).mpr hw

theorem transverse_position {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] {C D : Set S}
    (c : Bicollar C) (j : Nonempty (D ≃ₜ Circle)) (neq : C ≠ D) :
    ∃ A : Set S, CurveIsotopic ∅ C A ∧ CrossesLocally A D :=
  transverse_position_rel c j neq isClosed_empty (disjoint_empty _)

end Surface.Epstein
end

