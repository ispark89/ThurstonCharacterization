/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import CyclicCover.OrderedStrip
@[expose] public section
open Set Function Topology
noncomputable section
namespace Surface.Curves

/-- Choose the side of a parametrized proper line using an open set
whose relative boundary is contained in that line. -/
theorem straight_side {w : ℝ → ℂ} (hw : IsClosedEmbedding w)
    {V : Set ℂ} (op : IsOpen V) (off : Disjoint V (range w))
    (bd : closure V ⊆ V ∪ range w) (inside : V.Nonempty)
    (outside : (V ∪ range w)ᶜ.Nonempty) :
    ∃ E : ℂ ≃ₜ ℝ × ℝ, (∀ t, E (w t) = (t,0)) ∧
      ∀ x, x ∈ V ↔ 0 < (E x).2 := by
  obtain ⟨e,eq⟩ := straight_exact hw
  have zero (x : ℂ) : (e x).2 = 0 ↔ x ∈ range w := by
    constructor
    · intro h
      exact ⟨(e x).1,e.injective (by rw [eq,← h])⟩
    · rintro ⟨t,rfl⟩; rw [eq]
  have const (I : Set ℝ) (c : IsPreconnected I) (n : 0 ∉ I)
      {x y : ℂ} (hx : (e x).2 ∈ I) (hy : (e y).2 ∈ I) (a : x ∈ V) : y ∈ V := by
    have con : IsPreconnected (e ⁻¹' (univ ×ˢ I)) := by
      rw [← e.image_symm]
      exact (isPreconnected_univ.prod c).image _ e.symm.continuous.continuousOn
    apply con.subset_of_closure_inter_subset op ⟨x,⟨trivial,hx⟩,a⟩ _ (show y ∈ _ from ⟨trivial,hy⟩)
    rintro z ⟨h,k⟩
    exact (bd h).resolve_right fun hz => n ((zero z).mpr hz ▸ k.2)
  obtain ⟨x,hx⟩ := inside
  obtain ⟨y,hy⟩ := outside
  have nx : (e x).2 ≠ 0 := fun h => disjoint_left.mp off hx ((zero x).mp h)
  have ny : (e y).2 ≠ 0 := fun h => hy (Or.inr ((zero y).mp h))
  have minus {a b : ℂ} (ha : (e a).2 < 0) (hb : (e b).2 < 0) :=
    const (Iio 0) isPreconnected_Iio (by simp) (x:=a) (y:=b) ha hb
  have plus {a b : ℂ} (ha : 0 < (e a).2) (hb : 0 < (e b).2) :=
    const (Ioi 0) isPreconnected_Ioi (by simp) (x:=a) (y:=b) ha hb
  have nv (z : ℂ) (h : z ∈ V) : (e z).2 ≠ 0 :=
    fun a => disjoint_left.mp off h ((zero z).mp a)
  rcases nx.lt_or_gt with l|r
  · have p : 0 < (e y).2 := ny.lt_or_gt.resolve_left fun t => hy (Or.inl (minus l t hx))
    refine ⟨e.trans ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)),
      fun t => by simp [eq],fun z => ?_⟩
    change z ∈ V ↔ 0 < -(e z).2
    rw [neg_pos]
    exact ⟨fun h => (nv z h).lt_or_gt.resolve_right fun a => hy (Or.inl (plus a p h)),
      fun a => minus l a hx⟩
  · have m : (e y).2 < 0 := ny.lt_or_gt.resolve_right fun t => hy (Or.inl (plus r t hx))
    exact ⟨e,eq,fun z => ⟨fun h => (nv z h).lt_or_gt.resolve_left fun a =>
      hy (Or.inl (minus a m h)),fun a => plus r a hx⟩⟩

structure HalfFrame where
  l : ℝ → ℂ
  r : ℝ → ℂ
  a : ℝ → ℂ
  el : IsClosedEmbedding l
  er : IsClosedEmbedding r
  ea : IsClosedEmbedding a
  start : l 0 = a 0
  finish : r 0 = a 1
  L : ℂ → ℝ
  R : ℂ → ℝ
  H : ℂ → ℝ
  cl : Continuous L
  cr : Continuous R
  ch : Continuous H
  zl : ∀ x, L x = 0 ↔ x ∈ range l
  zr : ∀ x, R x = 0 ↔ x ∈ range r
  zh : ∀ x, H x = 0 ↔ x ∈ range a
  lr : ∀ t, 0 < L (r t)
  rl : ∀ t, 0 < R (l t)
  la : ∀ t, 0 ≤ L (a t) ↔ 0 ≤ t
  ra : ∀ t, 0 ≤ R (a t) ↔ t ≤ 1
  hl : ∀ t, 0 ≤ H (l t) ↔ 0 ≤ t
  hr : ∀ t, 0 ≤ H (r t) ↔ 0 ≤ t
  inside : ∃ x, 0 < L x ∧ 0 < R x ∧ 0 < H x
  la0 : ∀ t, L (a t) = 0 → t = 0
  ra0 : ∀ t, R (a t) = 0 → t = 1

namespace HalfFrame
variable (P : HalfFrame)
def boundary (t : ℝ) := if t ≤ 0 then P.l (-t) else if t ≤ 1 then P.a t else P.r (t-1)
theorem left {t : ℝ} (h : t ≤ 0) : P.boundary t = P.l (-t) := by simp [boundary,h]
theorem mid {t : ℝ} (h : 0 ≤ t) (k : t ≤ 1) : P.boundary t = P.a t := by
  rcases h.eq_or_lt with e|e
  · subst t; simp [boundary,P.start]
  · simp [boundary,e.not_ge,k]
theorem right {t : ℝ} (h : 1 ≤ t) : P.boundary t = P.r (t-1) := by
  rcases h.eq_or_lt with e|e
  · subst t; simp [boundary,P.finish]
  · simp [boundary,e.not_ge,show ¬ t ≤ 0 by linarith]

theorem embedded : IsClosedEmbedding P.boundary := by
  have c : Continuous P.boundary := by
    apply (P.el.continuous.comp continuous_neg).if_le _ continuous_id continuous_const
    · intro x h; change x = 0 at h; subst x; simp [P.start]
    · apply P.ea.continuous.if_le (P.er.continuous.comp
        (continuous_id.sub continuous_const)) continuous_id continuous_const
      intro x h; change x = 1 at h; subst x; simp [P.finish]
  have l (s t : ℝ) (e : P.l s = P.a t) : t = 0 ∧ s = 0 := by
    have z := P.la0 t ((P.zl _).mpr ⟨s,e⟩)
    subst t; exact ⟨rfl,P.el.injective (e.trans P.start.symm)⟩
  have r (s t : ℝ) (e : P.r s = P.a t) : t = 1 ∧ s = 0 := by
    have z := P.ra0 t ((P.zr _).mpr ⟨s,e⟩)
    subst t; exact ⟨rfl,P.er.injective (e.trans P.finish.symm)⟩
  have dis (s t : ℝ) (e : P.l s = P.r t) : False :=
    (P.lr t).ne' ((P.zl _).mpr ⟨s,e⟩)
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap c
  · intro s t e
    unfold boundary at e
    split_ifs at e
    · linarith [P.el.injective e]
    · linarith [l _ _ e]
    · exact (dis _ _ e).elim
    · linarith [l _ _ e.symm]
    · exact P.ea.injective e
    · linarith [r _ _ e.symm]
    · exact (dis _ _ e.symm).elim
    · linarith [r _ _ e]
    · linarith [P.er.injective e]
  · intro K hk
    have eq : P.boundary '' K =
        (P.l ∘ Neg.neg) '' (K ∩ Iic 0) ∪ P.a '' (K ∩ Icc 0 1) ∪
        (P.r ∘ (fun t => t-1)) '' (K ∩ Ici 1) := by
      ext x
      constructor
      · rintro ⟨t,ht,rfl⟩
        rcases le_total t 0 with h|h
        · exact Or.inl (Or.inl ⟨t,⟨ht,h⟩,(P.left h).symm⟩)
        rcases le_total t 1 with k|k
        · exact Or.inl (Or.inr ⟨t,⟨ht,h,k⟩,(P.mid h k).symm⟩)
        · exact Or.inr ⟨t,⟨ht,k⟩,(P.right k).symm⟩
      · rintro ((⟨t,⟨ht,h⟩,rfl⟩|⟨t,⟨ht,h,k⟩,rfl⟩)|⟨t,⟨ht,h⟩,rfl⟩)
        · exact ⟨t,ht,P.left h⟩
        · exact ⟨t,ht,P.mid h k⟩
        · exact ⟨t,ht,P.right h⟩
    rw [eq]
    exact (((P.el.comp (Homeomorph.neg ℝ).isClosedEmbedding).isClosedMap _
      (hk.inter isClosed_Iic)).union (P.ea.isClosedMap _ (hk.inter isClosed_Icc))).union
      ((P.er.comp (Homeomorph.subRight (1:ℝ)).isClosedEmbedding).isClosedMap _ (hk.inter isClosed_Ici))

def U := {x | 0 < P.L x ∧ 0 < P.R x ∧ 0 < P.H x}
def K := {x | 0 ≤ P.L x ∧ 0 ≤ P.R x ∧ 0 ≤ P.H x}

theorem decomp : P.K = P.U ∪ range P.boundary := by
  ext x
  constructor
  · rintro ⟨a,b,c⟩
    rcases a.eq_or_lt with a|a
    · obtain ⟨t,rfl⟩ := (P.zl x).mp a.symm
      have h := (P.hl t).mp c
      exact Or.inr ⟨-t,by rw [P.left (neg_nonpos.mpr h),neg_neg]⟩
    rcases b.eq_or_lt with b|b
    · obtain ⟨t,rfl⟩ := (P.zr x).mp b.symm
      have h := (P.hr t).mp c
      exact Or.inr ⟨t+1,by rw [P.right (by linarith),add_sub_cancel_right]⟩
    rcases c.eq_or_lt with c|c
    · obtain ⟨t,rfl⟩ := (P.zh x).mp c.symm
      exact Or.inr ⟨t,P.mid ((P.la t).mp a.le) ((P.ra t).mp b.le)⟩
    exact Or.inl ⟨a,b,c⟩
  · rintro (⟨a,b,c⟩|⟨t,rfl⟩)
    · exact ⟨a.le,b.le,c.le⟩
    rcases le_total t 0 with h|h
    · rw [P.left h]
      exact ⟨((P.zl _).mpr (mem_range_self _)).ge,(P.rl _).le,(P.hl _).mpr (by linarith)⟩
    rcases le_total t 1 with k|k
    · rw [P.mid h k]
      exact ⟨(P.la _).mpr h,(P.ra _).mpr k,((P.zh _).mpr (mem_range_self _)).ge⟩
    · rw [P.right k]
      exact ⟨(P.lr _).le,((P.zr _).mpr (mem_range_self _)).ge,(P.hr _).mpr (by linarith)⟩

theorem flatten :
    ∃ E : ℂ ≃ₜ ℝ × ℝ, (∀ t, E (P.boundary t) = (t,0)) ∧
      ∀ x, x ∈ P.K ↔ 0 ≤ (E x).2 := by
  have op : IsOpen P.U := (isOpen_lt continuous_const P.cl).inter
    ((isOpen_lt continuous_const P.cr).inter (isOpen_lt continuous_const P.ch))
  have cl : IsClosed P.K := (isClosed_le continuous_const P.cl).inter
    ((isClosed_le continuous_const P.cr).inter (isClosed_le continuous_const P.ch))
  have dis : Disjoint P.U (range P.boundary) := by
    apply disjoint_left.mpr
    rintro _ ⟨a,b,c⟩ ⟨t,rfl⟩
    unfold boundary at a b c
    split_ifs at a b c
    · exact a.ne' ((P.zl _).mpr (mem_range_self _))
    · exact c.ne' ((P.zh _).mpr (mem_range_self _))
    · exact b.ne' ((P.zr _).mpr (mem_range_self _))
  have sub : closure P.U ⊆ P.U ∪ range P.boundary := by
    rw [← P.decomp]; exact closure_minimal (by rw [P.decomp]; exact subset_union_left) cl
  have out : (P.U ∪ range P.boundary)ᶜ.Nonempty := by
    rw [← P.decomp]
    exact ⟨P.a (-1),fun h => (by norm_num : ¬ (0:ℝ) ≤ -1) ((P.la _).mp h.1)⟩
  obtain ⟨e,eq,side⟩ := straight_side P.embedded op dis sub P.inside out
  refine ⟨e,eq,fun x => ?_⟩
  rw [P.decomp,mem_union,side]
  constructor
  · rintro (h|⟨t,rfl⟩)
    · exact h.le
    · rw [eq]
  · intro h
    exact h.eq_or_lt.elim (fun a => Or.inr ⟨(e x).1,e.injective (by rw [eq,a])⟩) Or.inl

theorem transfer (Q : HalfFrame) :
    ∃ e : ℂ ≃ₜ ℂ, (∀ t, e (P.boundary t) = Q.boundary t) ∧
      ∀ x, x ∈ P.K ↔ e x ∈ Q.K := by
  obtain ⟨a,ha,sa⟩ := P.flatten
  obtain ⟨b,hb,sb⟩ := Q.flatten
  refine ⟨a.trans b.symm,fun t => by simp [ha,← hb t],fun x => ?_⟩
  rw [sa,sb]; simp

open Complex
def model : HalfFrame where
  l t := t * I
  r t := 1 + t * I
  a := ofReal
  el := (Homeomorph.mulRight₀ I I_ne_zero).isClosedEmbedding.comp
    isUniformEmbedding_ofReal.isClosedEmbedding
  er := (Homeomorph.addLeft (1:ℂ)).isClosedEmbedding.comp
    ((Homeomorph.mulRight₀ I I_ne_zero).isClosedEmbedding.comp
    isUniformEmbedding_ofReal.isClosedEmbedding)
  ea := isUniformEmbedding_ofReal.isClosedEmbedding
  start := by simp
  finish := by simp
  L := re
  R z := 1 - z.re
  H := im
  cl := continuous_re
  cr := continuous_const.sub continuous_re
  ch := continuous_im
  zl x := by simp [mem_range,Complex.ext_iff,eq_comm]
  zr x := by simp [mem_range,Complex.ext_iff,eq_comm]; constructor <;> intro h <;> linarith
  zh x := by simp [mem_range,Complex.ext_iff,eq_comm]
  lr := by simp
  rl := by simp
  la := by simp
  ra := by simp
  hl := by simp
  hr := by simp
  inside := ⟨1/2+I,by norm_num⟩
  la0 := by simp
  ra0 := by intro t; simp; intro h; linarith

def xy (p : Band) : ℂ := (p.1.val : ℂ) + p.2 * I

theorem param :
    ∃ b : Band → ℂ, IsClosedEmbedding b ∧ b '' {x | 0 ≤ x.2} = P.K ∧
      (∀ s, b (s,0) = P.a s.val) ∧
      ∀ t : ℝ, 0 ≤ t → b (⟨0,by simp⟩,t) = P.l t ∧ b (⟨1,by simp⟩,t) = P.r t := by
  obtain ⟨e,bdy,h⟩ := model.transfer P
  have emb : IsClosedEmbedding xy := by
    have eq : xy = Complex.equivRealProdCLM.toHomeomorph.symm ∘ (fun p : Band => (p.1.val,p.2)) := by
      funext p; simp [xy,Complex.equivRealProdCLM_symm_apply]
    rw [eq]
    exact Complex.equivRealProdCLM.toHomeomorph.symm.isClosedEmbedding.comp
      (isClosed_Icc.isClosedEmbedding_subtypeVal.prodMap (Homeomorph.refl ℝ).isClosedEmbedding)
  refine ⟨e ∘ xy,e.isClosedEmbedding.comp emb,?_,?_,?_⟩
  · ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [← h]
    change e x ∈ (e ∘ xy) '' _ ↔ 0 ≤ x.re ∧ 0 ≤ 1 - x.re ∧ 0 ≤ x.im
    constructor
    · rintro ⟨p,hp,eq⟩
      have a := e.injective eq
      change xy p = x at a
      subst x
      simpa [xy] using (show 0 ≤ p.1.val ∧ p.1.val ≤ 1 ∧ 0 ≤ p.2 from
        ⟨p.1.property.1,p.1.property.2,hp⟩)
    · rintro ⟨a,b,c⟩
      exact ⟨(⟨x.re,a,sub_nonneg.mp b⟩,x.im),c,by simp [xy]⟩
  · intro s
    have a := bdy s.val
    rw [model.mid s.property.1 s.property.2,P.mid s.property.1 s.property.2] at a
    simpa [xy,model] using a
  · intro t ht
    have a := bdy (-t)
    have b := bdy (t+1)
    rw [model.left (by linarith),P.left (by linarith),neg_neg] at a
    rw [model.right (by linarith),P.right (by linarith),add_sub_cancel_right] at b
    constructor
    · simpa [xy,model] using a
    · simpa [xy,model] using b
end HalfFrame
namespace OrderedCut
variable {d : ℂ ≃ₜ ℂ} (C : OrderedCut d)

theorem half_param (axis : IsClosedEmbedding C.u)
    {w : ℝ → ℂ} (ew : IsClosedEmbedding w)
    (line : range w = C.F ⁻¹' {0}) (start : w 0 = C.u 0)
    {H : ℂ → ℝ} (ch : Continuous H) (oh : IsOpenMap H)
    (zero : ∀ x, H x = 0 ↔ x ∈ range C.u)
    (l : ∀ t, 0 ≤ H (w t) ↔ 0 ≤ t) (r : ∀ t, 0 ≤ H (d (w t)) ↔ 0 ≤ t) :
    ∃ b : Band → ℂ, IsClosedEmbedding b ∧
      b '' {x | 0 ≤ x.2} = C.region ∩ {z | 0 ≤ H z} ∧
      (∀ s, b (s,0) = C.u s.val) ∧
      ∀ t : ℝ, 0 ≤ t → b (⟨0,by simp⟩,t) = w t ∧ b (⟨1,by simp⟩,t) = d (w t) := by
  let R := fun x => -C.F (d.symm x)
  have cr : Continuous R := (C.cont.comp d.symm.continuous).neg
  have back (t : ℝ) : R (C.u t) = -C.F (C.u (t-1)) := by
    have e : d.symm (C.u t) = C.u (t-1) := by
      apply d.injective; rw [d.apply_symm_apply,C.step,sub_add_cancel]
    unfold R; rw [e]
  have ax0 (t : ℝ) (h : C.F (C.u t) = 0) : t = 0 := by
    rcases lt_trichotomy t 0 with a|a|a
    · exact ((C.left _ a).ne h).elim
    · exact a
    · exact ((C.right _ a).ne' h).elim
  have wl (t : ℝ) : C.F (w t) = 0 := by
    change w t ∈ C.F ⁻¹' {0}; rw [← line]; exact mem_range_self _
  have inside : ∃ x, 0 < C.F x ∧ 0 < R x ∧ 0 < H x := by
    let V := {x | 0 < C.F x ∧ 0 < R x}
    have op : IsOpen V := (isOpen_lt continuous_const C.cont).inter (isOpen_lt continuous_const cr)
    have hv : C.u (1/2) ∈ V := ⟨C.right _ (by norm_num),by
      rw [back]; exact neg_pos.mpr (C.left _ (by norm_num))⟩
    have mem : (0:ℝ) ∈ H '' V := ⟨_,hv,(zero _).mpr (mem_range_self _)⟩
    obtain ⟨_,⟨x,hx,rfl⟩,hp⟩ := mem_closure_iff_nhds.mp
      (show (0:ℝ) ∈ closure (Ioi 0) by rw [closure_Ioi]; exact le_rfl)
      _ ((oh V op).mem_nhds mem)
    exact ⟨x,hx.1,hx.2,hp⟩
  let P : HalfFrame := {
    l := w
    r := d ∘ w
    a := C.u
    el := ew
    er := d.isClosedEmbedding.comp ew
    ea := axis
    start := start
    finish := by simp [start,C.step]
    L := C.F
    R := R
    H := H
    cl := C.cont
    cr := cr
    ch := ch
    zl := by intro x; rw [line]; rfl
    zr := by
      intro x
      rw [range_comp,line,← d.preimage_symm]
      simp [R]
    zh := zero
    lr := fun t => C.forward (wl t).ge
    rl := by
      intro t
      apply neg_pos.mpr
      by_contra! h
      have a := C.forward h
      rw [d.apply_symm_apply,wl] at a
      exact lt_irrefl _ a
    la := by
      intro t
      constructor
      · exact fun h => le_of_not_gt fun a => h.not_gt (C.left _ a)
      · intro a; rcases a.eq_or_lt with e|e
        · rw [← e,C.center]
        · exact (C.right _ e).le
    ra := by
      intro t
      rw [back,neg_nonneg]
      constructor
      · exact fun h => le_of_not_gt fun a => h.not_gt (C.right _ (sub_pos.mpr a))
      · intro a; rcases a.eq_or_lt with e|e
        · rw [e,sub_self,C.center]
        · exact (C.left _ (sub_neg.mpr e)).le
    hl := l
    hr := r
    inside := inside
    la0 := ax0
    ra0 := by intro t ht; rw [back,neg_eq_zero] at ht; exact sub_eq_zero.mp (ax0 _ ht) }
  have eq : P.K = C.region ∩ {z | 0 ≤ H z} := by
    ext x
    change (0 ≤ C.F x ∧ 0 ≤ -C.F (d.symm x) ∧ 0 ≤ H x) ↔
      (0 ≤ C.F x ∧ C.F (d.symm x) ≤ 0) ∧ 0 ≤ H x
    rw [neg_nonneg,and_assoc]
  rw [← eq]
  exact P.param

/-- An oriented transverse cut yields the two compatible half-strips.
The signs specify which rays on the two lines point into the same side. -/
theorem fundamental (axis : IsClosedEmbedding C.u)
    {w : ℝ → ℂ} (ew : IsClosedEmbedding w)
    (line : range w = C.F ⁻¹' {0}) (start : w 0 = C.u 0)
    {H : ℂ → ℝ} (ch : Continuous H) (oh : IsOpenMap H)
    (zero : ∀ x, H x = 0 ↔ x ∈ range C.u)
    (l : ∀ t, 0 ≤ H (w t) ↔ 0 ≤ t) (r : ∀ t, 0 ≤ H (d (w t)) ↔ 0 ≤ t) :
    Nonempty (FundamentalBand d) := by
  have axis0 (t : ℝ) (h : C.F (C.u t) = 0) : t = 0 := by
    rcases lt_trichotomy t 0 with a|a|a
    · exact ((C.left _ a).ne h).elim
    · exact a
    · exact ((C.right _ a).ne' h).elim
  have z (t : ℝ) : H (w t) = 0 ↔ t = 0 := by
    rw [zero]
    constructor
    · rintro ⟨s,hs⟩
      have f : C.F (C.u s) = 0 := by
        change C.u s ∈ C.F ⁻¹' {0}; rw [← line,hs]; exact mem_range_self _
      rw [axis0 s f] at hs
      exact ew.injective (hs.symm.trans start.symm)
    · rintro rfl; exact ⟨0,start.symm⟩
  have zd (t : ℝ) : H (d (w t)) = 0 ↔ t = 0 := by
    rw [zero,← z,zero]
    constructor
    · rintro ⟨s,hs⟩
      exact ⟨s-1,d.injective (by rw [C.step,sub_add_cancel,hs])⟩
    · rintro ⟨s,hs⟩; exact ⟨s+1,by rw [← C.step,hs]⟩
  have rev (f : ℝ → ℝ) (a : ∀ t, 0 ≤ f t ↔ 0 ≤ t)
      (b : ∀ t, f t = 0 ↔ t = 0) (t : ℝ) : 0 ≤ -f (-t) ↔ 0 ≤ t := by
    rw [neg_nonneg,le_iff_lt_or_eq,← not_le,a,b]; constructor <;> intro h
    · rcases h with h|h <;> linarith
    · rcases h.eq_or_lt with e|e
      · right; linarith
      · left; linarith
  obtain ⟨b,eb,ib,mb,hb⟩ := C.half_param axis ew line start ch oh zero l r
  let v := w ∘ (Homeomorph.neg ℝ)
  have ev : IsClosedEmbedding v := ew.comp (Homeomorph.neg ℝ).isClosedEmbedding
  have rg : range v = C.F ⁻¹' {0} := by
    rw [show v = w ∘ (Homeomorph.neg ℝ) by rfl,range_comp,
      (Homeomorph.neg ℝ).surjective.range_eq,image_univ,line]
  obtain ⟨a,ea,ia,ma,ha⟩ := C.half_param axis ev rg (by simp [v,start]) ch.neg
    ((isOpenMap_neg ℝ).comp oh) (by intro x; rw [Pi.neg_apply,neg_eq_zero,zero])
    (rev _ l z) (rev _ r zd)
  let j := (Homeomorph.refl (Icc (0:ℝ) 1)).prodCongr (Homeomorph.neg ℝ)
  have jm (p : Band) : j p = (p.1,-p.2) := rfl
  have meet {p q : Band} (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (e : a p = b q) :
      p.2 = 0 := by
    have m := ia ▸ (show a p ∈ a '' {x | 0 ≤ x.2} from ⟨p,hp,rfl⟩)
    have n := ib ▸ (show b q ∈ b '' {x | 0 ≤ x.2} from ⟨q,hq,rfl⟩)
    have h : H (a p) = 0 := le_antisymm (neg_nonneg.mp m.2) (e.symm ▸ n.2)
    obtain ⟨t,ht⟩ := (zero _).mp h
    have mem : C.u t ∈ C.region := ht.symm ▸ m.1
    have lo : 0 ≤ t := le_of_not_gt fun k => mem.1.not_gt (C.left _ k)
    have hi : t ≤ 1 := by
      have back : d.symm (C.u t) = C.u (t-1) := by
        apply d.injective; rw [d.apply_symm_apply,C.step,sub_add_cancel]
      have hh := mem.2
      rw [back] at hh
      exact le_of_not_gt fun k => hh.not_gt (C.right _ (sub_pos.mpr k))
    have eq : p = (⟨t,lo,hi⟩,0) := ea.injective (ht.symm.trans (ma ⟨t,lo,hi⟩).symm)
    rw [eq]
  apply C.of_halves (a ∘ j) b (ea.comp j.isClosedEmbedding) eb _ _ _ w line _ hb
  · rintro ⟨s,t⟩ h
    change t = 0 at h; subst t; simp [jm,ma,mb]
  · intro x y h k e
    have he := meet (p:=j x) (q:=y) (by rw [jm]; exact neg_nonneg.mpr h.le) k.le e
    rw [jm] at he
    exact (neg_ne_zero.mpr h.ne) he
  · have im : (a ∘ j) '' {x | x.2 ≤ 0} = a '' {x | 0 ≤ x.2} := by
      rw [image_comp]
      congr 1
      ext p
      rw [← j.preimage_symm]
      change -p.2 ≤ 0 ↔ 0 ≤ p.2
      exact neg_nonpos
    rw [im,ia,ib]
    ext x
    simp only [mem_union,mem_inter_iff,mem_ofPred,Pi.neg_apply,neg_nonneg]
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (le_total (H x) 0).imp (fun t => ⟨h,t⟩) (fun t => ⟨h,t⟩)⟩
  · intro t ht
    simpa [jm,v] using ha (-t) (neg_nonneg.mpr ht)
end OrderedCut
end Surface.Curves
end
open Surface.Curves
#print axioms HalfFrame.param
#print axioms OrderedCut.half_param
#print axioms OrderedCut.fundamental
