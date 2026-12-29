/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import CyclicCover.TransverseLift
public import CyclicCover.StripPasting
@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Surface.Covering
open Set Function Topology Metric Filter
noncomputable section
namespace Surface.Curves

/-- The two sides of a locally finite family of crosscuts, numbered
by their crossings with the invariant lifted curve. -/
structure OrderedCut (d : ℂ ≃ₜ ℂ) where
  u : ℝ → ℂ
  step : ∀ t, d (u t) = u (t+1)
  F : ℂ → ℝ
  cont : Continuous F
  left : ∀ t, t < 0 → F (u t) < 0
  right : ∀ t, 0 < t → 0 < F (u t)
  center : F (u 0) = 0
  line : IsPreconnected (F ⁻¹' {0})
  side : IsPreconnected (F ⁻¹' Ici 0)
  apart : Disjoint (F ⁻¹' {0}) (d '' (F ⁻¹' {0}))
  lf : LocallyFinite fun i : ℤ => (d^i) '' (F ⁻¹' {0})

namespace OrderedCut
variable {d : ℂ ≃ₜ ℂ} (C : OrderedCut d)

def region := {x | 0 ≤ C.F x ∧ C.F (d.symm x) ≤ 0}

theorem forward {x : ℂ} (hx : 0 ≤ C.F x) : 0 < C.F (d x) := by
  have neg (z : ℂ) (hz : C.F z = 0) : C.F (d.symm z) < 0 := by
    by_contra! h
    have n : C.F (d.symm (C.u 0)) < 0 := by
      have e : d.symm (C.u 0) = C.u (-1) := by
        apply d.injective; rw [d.apply_symm_apply,C.step]; simp
      rw [e]; exact C.left _ neg_one_lt_zero
    obtain ⟨y,hy,eq⟩ := C.line.intermediate_value
      (show C.u 0 ∈ _ from C.center) (show z ∈ _ from hz)
      (C.cont.comp d.symm.continuous).continuousOn (show (0:ℝ) ∈ _ from ⟨n.le,h⟩)
    exact disjoint_left.mp C.apart hy ⟨d.symm y,eq,d.apply_symm_apply y⟩
  by_contra! h
  have a : 0 < C.F (d (C.u 0)) := by rw [C.step,zero_add]; exact C.right _ one_pos
  obtain ⟨y,hy,eq⟩ := C.side.intermediate_value (show x ∈ _ from hx)
    (show C.u 0 ∈ _ from C.center.ge) (C.cont.comp d.continuous).continuousOn
    (show (0:ℝ) ∈ _ from ⟨h,a.le⟩)
  have bad := neg (d y) eq
  rw [d.symm_apply_apply] at bad
  exact bad.not_ge hy

theorem forward_iter (x : ℂ) (hx : 0 ≤ C.F x) (n : ℕ) (hn : 0 < n) :
    0 < C.F ((d^n) x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ',Homeomorph.mul_apply]
    apply C.forward
    by_cases e : n = 0
    · simpa [e] using hx
    · exact (ih (by omega)).le

theorem far (n : ℤ) (hn : 2 ≤ n) {x : ℂ} (hx : x ∈ C.region) :
    (d^n) x ∉ C.region := by
  let m := (n-1).toNat
  have e : n = 1 + (m:ℤ) := by unfold m; omega
  intro h
  have bad := h.2
  rw [e,zpow_add,zpow_one,zpow_natCast,Homeomorph.mul_apply,d.symm_apply_apply] at bad
  exact bad.not_gt (C.forward_iter x hx.1 m (by unfold m; omega))

def tile (i : ℤ) := (d^i) '' C.region
theorem separate {i j : ℤ} (h : i+2 ≤ j) : Disjoint (C.tile i) (C.tile j) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  apply C.far (j-i) (by omega) hy
  have eq : d^j = d^i * d^(j-i) := by rw [← zpow_add]; congr 1; omega
  rw [eq,Homeomorph.mul_apply] at e
  rwa [(d^i).injective e]

theorem cover : (⋃ i, C.tile i) = univ :=
  between_successive d C.step C.cont C.left C.right C.lf

theorem locallyFinite : LocallyFinite C.tile := by
  intro x
  let K := closedBall x 1
  have kx : x ∈ K := mem_closedBall_self zero_le_one
  have con : IsPreconnected K := (convex_closedBall x 1).isPreconnected
  let L := fun i : ℤ => (d^i) '' (C.F ⁻¹' {0})
  let A := {i : ℤ | (L i ∩ K).Nonempty}
  have fin : A.Finite := C.lf.finite_nonempty_inter_compact (isCompact_closedBall x 1)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ i, C.tile i by rw [C.cover]; trivial)
  refine ⟨K,closedBall_mem_nhds x one_pos,?_⟩
  apply ((fin.union (fin.image (fun i => i-1))).union (finite_Icc (j-1) (j+1))).subset
  intro i hi
  obtain ⟨_,⟨y,hy,rfl⟩,ky⟩ := hi
  let e := (d^i).symm
  by_cases h : 0 ≤ C.F (e x)
  · by_cases k : C.F (d.symm (e x)) ≤ 0
    · have mem : x ∈ C.tile i := ⟨e x,⟨h,k⟩,(d^i).apply_symm_apply x⟩
      right
      constructor
      · by_contra! lt; exact disjoint_left.mp (C.separate (show i+2 ≤ j by omega)) mem hj
      · by_contra! lt; exact disjoint_left.mp (C.separate (show j+2 ≤ i by omega)) hj mem
    · have t : C.F (d.symm (e ((d^i) y))) ≤ 0 := by simpa [e] using hy.2
      obtain ⟨z,hz,eq⟩ := con.intermediate_value ky kx
        (C.cont.comp (d.symm.continuous.comp e.continuous)).continuousOn
        (show (0:ℝ) ∈ _ from ⟨t,(not_le.mp k).le⟩)
      left; right
      refine ⟨i+1,⟨z,⟨d.symm (e z),eq,?_⟩,hz⟩,by ring⟩
      simp [zpow_add_one,Homeomorph.mul_apply,e]
  · have t : 0 ≤ C.F (e ((d^i) y)) := by simpa [e] using hy.1
    obtain ⟨z,hz,eq⟩ := con.intermediate_value kx ky
      (C.cont.comp e.continuous).continuousOn (show (0:ℝ) ∈ _ from ⟨(not_le.mp h).le,t⟩)
    exact Or.inl (Or.inl ⟨z,⟨e z,eq,(d^i).apply_symm_apply z⟩,hz⟩)

/-- The parametrization need only describe one closed region and its two edges. -/
def band (b : Band → ℂ) (emb : IsClosedEmbedding b) (rg : range b = C.region)
    (edge : ∀ t, b (⟨1,by simp⟩,t) = d (b (⟨0,by simp⟩,t)))
    (base : range (fun t : ℝ => b (⟨0,by simp⟩,t)) = C.F ⁻¹' {0}) :
    FundamentalBand d where
  b := b
  emb := emb
  join := edge
  adjacent := by
    intro u v eq
    have hu : b u ∈ C.region := rg ▸ mem_range_self u
    have hv : b v ∈ C.region := rg ▸ mem_range_self v
    have a := hu.2
    rw [eq,d.symm_apply_apply] at a
    have zero : b v ∈ C.F ⁻¹' {0} := le_antisymm a hv.1
    rw [← base] at zero
    obtain ⟨t,ht⟩ := zero
    have h : u = (⟨1,by simp⟩,t) := emb.injective
      (eq.trans ((congrArg d ht.symm).trans (edge t).symm))
    rw [h]
  far := by
    intro n hn u v e
    apply C.far n hn (show b v ∈ C.region from rg ▸ mem_range_self v)
    rw [← e,← rg]; exact mem_range_self u
  lf := by
    have eq : (fun i : ℤ => range (fun u => (d^i) (b u))) = C.tile := by
      funext i
      change range ((d^i : ℂ ≃ₜ ℂ) ∘ b) = (d^i) '' C.region
      rw [range_comp,rg]
    rw [eq]; exact C.locallyFinite
  hits := by
    intro x
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp (show x ∈ ⋃ i, C.tile i by rw [C.cover]; trivial)
    rw [← rg] at hy
    obtain ⟨u,rfl⟩ := hy
    exact ⟨i,u,rfl⟩
end OrderedCut

/-- A proper transversal downstairs suffices. No auxiliary closed curve
on the original surface is required. -/
theorem orbit_transversal {d : ℂ ≃ₜ ℂ} {w : ℝ → ℂ}
    (free : ∀ i j : ℤ, ∀ x : ℂ, (d^i) x = (d^j) x → i = j)
    (localQ : IsLocallyInjective (deckOrbitMap d))
    (cw : Continuous w) (hw : IsClosedEmbedding (deckOrbitMap d ∘ w)) :
    IsClosedEmbedding w ∧
    Pairwise (fun i j : ℤ => Disjoint ((d^i) '' range w) ((d^j) '' range w)) ∧
    LocallyFinite (fun i : ℤ => (d^i) '' range w) := by
  let q := deckOrbitMap d
  have cq : Continuous q := continuous_quotient_mk'
  have fixed (n : ℤ) (x : ℂ) : q ((d^n) x) = q x :=
    (Quotient.sound (s:=deckOrbitRel d) (a:=x) ⟨n,rfl⟩).symm
  have sep {i j : ℤ} {s t : ℝ} (e : (d^i) (w s) = (d^j) (w t)) : i = j := by
    have st := hw.injective (show q (w s) = q (w t) by rw [← fixed i,← fixed j (w t),e])
    subst t; exact free i j _ e
  refine ⟨?_,?_,?_⟩
  · have proper : IsProperMap w := by
      refine (isProperMap_iff_tendsto_cocompact).mpr ⟨cw,?_⟩
      intro A ha
      obtain ⟨K,kc,sub⟩ := Filter.mem_cocompact.mp ha
      change w ⁻¹' A ∈ cocompact ℝ
      apply Filter.mem_of_superset (show (q ∘ w) ⁻¹' (q '' K)ᶜ ∈ cocompact ℝ from hw.tendsto_cocompact ((kc.image cq).compl_mem_cocompact))
      exact fun t ht => sub (fun h => ht ⟨w t,h,rfl⟩)
    exact IsClosedEmbedding.of_continuous_injective_isClosedMap cw
      (IsEmbedding.of_comp cw cq hw.isEmbedding).injective proper.isClosedMap
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩ ⟨_,⟨t,rfl⟩,e⟩
    exact ne (sep e.symm)
  · intro x
    by_cases h : q x ∈ range (q ∘ w)
    · obtain ⟨t,ht⟩ := h
      obtain ⟨i,hi⟩ := (show ∃ i : ℤ, (d^i) (w t) = x from Quotient.exact ht)
      obtain ⟨U,op,hx,inj⟩ := localQ x
      obtain ⟨V,ov,eq⟩ := hw.isEmbedding.isInducing.isOpen_iff.mp
        (op.preimage ((d^i).continuous.comp cw))
      have mem : q x ∈ V := by
        rw [← ht]
        change t ∈ (deckOrbitMap d ∘ w) ⁻¹' V
        rw [eq]; exact show (d^i) (w t) ∈ U by rwa [hi]
      refine ⟨U ∩ q ⁻¹' V,Filter.inter_mem (op.mem_nhds hx) ((ov.preimage cq).mem_nhds mem),
        (finite_singleton i).subset ?_⟩
      rintro j ⟨_,⟨_,⟨s,rfl⟩,rfl⟩,a,b⟩
      change q ((d^j) (w s)) ∈ V at b
      rw [fixed] at b
      have c : s ∈ (deckOrbitMap d ∘ w) ⁻¹' V := b
      rw [eq] at c
      exact sep (inj a c ((fixed j _).trans (fixed i _).symm))
    · refine ⟨q ⁻¹' (range (q ∘ w))ᶜ,
        (hw.isClosed_range.isOpen_compl.preimage cq).mem_nhds h,finite_empty.subset ?_⟩
      rintro j ⟨_,⟨_,⟨s,rfl⟩,rfl⟩,a⟩
      exact (a ⟨s,(fixed j _).symm⟩).elim

/-- Parametrized straightening, including the speed and orientation along the line. -/
theorem straight_exact {v : ℝ → ℂ} (hv : IsClosedEmbedding v) :
    ∃ E : ℂ ≃ₜ ℝ × ℝ, ∀ t, E (v t) = (t,0) := by
  obtain ⟨g,hg⟩ := proper_line_straightening hv
  let a := hv.isEmbedding.toHomeomorph
  let b := Complex.isUniformEmbedding_ofReal.isClosedEmbedding.isEmbedding.toHomeomorph
  let r : ℝ ≃ₜ ℝ := a.trans ((g.image (range v)).trans ((Homeomorph.setCongr hg).trans b.symm))
  have eq (t : ℝ) : (r t : ℂ) = g (v t) := by
    have h := b.apply_symm_apply ((Homeomorph.setCongr hg) ((g.image (range v)) (a t)))
    exact congrArg Subtype.val h
  refine ⟨g.trans (Complex.equivRealProdCLM.toHomeomorph.trans
    (Homeomorph.prodCongr r.symm (Homeomorph.refl ℝ))),fun t => ?_⟩
  change (r.symm (g (v t)).re,(g (v t)).im) = _
  rw [← eq]; simp

theorem proper_line_relative {v w : ℝ → ℂ} (hv : IsClosedEmbedding v)
    (hw : IsClosedEmbedding w) : ∃ E : ℂ ≃ₜ ℂ, ∀ t, E (v t) = w t := by
  obtain ⟨a,ha⟩ := straight_exact hv
  obtain ⟨b,hb⟩ := straight_exact hw
  exact ⟨a.trans b.symm,fun t => by simp [ha,← hb t]⟩

/-- Two planar extensions restricted to opposite half-strips. -/
theorem OrderedCut.of_halves {d : ℂ ≃ₜ ℂ} (C : OrderedCut d)
    (a b : Band → ℂ) (ca : IsClosedEmbedding a) (cb : IsClosedEmbedding b)
    (match0 : ∀ x, x.2 = (0:ℝ) → a x = b x)
    (sep : ∀ x y : Band, x.2 < 0 → 0 < y.2 → a x ≠ b y)
    (cover : a '' {x | x.2 ≤ 0} ∪ b '' {x | 0 ≤ x.2} = C.region)
    (w : ℝ → ℂ) (line : range w = C.F ⁻¹' {0})
    (lo : ∀ t : ℝ, t ≤ 0 → a (⟨0,by simp⟩,t) = w t ∧ a (⟨1,by simp⟩,t) = d (w t))
    (hi : ∀ t : ℝ, 0 ≤ t → b (⟨0,by simp⟩,t) = w t ∧ b (⟨1,by simp⟩,t) = d (w t)) :
    Nonempty (FundamentalBand d) := by
  let f : Band → ℂ := fun x => if x.2 ≤ 0 then a x else b x
  have l (x : Band) (h : x.2 ≤ 0) : f x = a x := ite_eq_left h
  have r (x : Band) (h : 0 ≤ x.2) : f x = b x := by
    rcases h.eq_or_lt with e|e
    · exact (l x e.ge).trans (match0 x e.symm)
    · exact ite_eq_right e.not_ge
  have img (K : Set Band) :
      f '' K = a '' (K ∩ {x | x.2 ≤ 0}) ∪ b '' (K ∩ {x | 0 ≤ x.2}) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases le_total x.2 0 with h|h
      · exact Or.inl ⟨x,⟨hx,h⟩,(l x h).symm⟩
      · exact Or.inr ⟨x,⟨hx,h⟩,(r x h).symm⟩
    · rintro (⟨x,⟨hx,h⟩,rfl⟩|⟨x,⟨hx,h⟩,rfl⟩)
      · exact ⟨x,hx,l x h⟩
      · exact ⟨x,hx,r x h⟩
  have cl : IsClosedMap f := by
    intro K hk
    rw [img]
    exact (ca.isClosedMap _ (hk.inter (isClosed_le continuous_snd continuous_const))).union
      (cb.isClosedMap _ (hk.inter (isClosed_le continuous_const continuous_snd)))
  have inj : Injective f := by
    intro x y e
    rcases lt_trichotomy x.2 0 with h|h|h
    · rcases le_or_gt y.2 0 with k|k
      · rw [l x h.le,l y k] at e; exact ca.injective e
      · rw [l x h.le,r y k.le] at e; exact (sep x y h k e).elim
    · rcases le_total y.2 0 with k|k
      · rw [l x h.le,l y k] at e; exact ca.injective e
      · rw [r x h.ge,r y k] at e; exact cb.injective e
    · rcases le_or_gt 0 y.2 with k|k
      · rw [r x h.le,r y k] at e; exact cb.injective e
      · rw [r x h.le,l y k.le] at e; exact (sep y x k h e.symm).elim
  have emb := IsClosedEmbedding.of_continuous_injective_isClosedMap
    (ca.continuous.if_le cb.continuous continuous_snd continuous_const match0) inj cl
  have rg : range f = C.region := by simpa [cover] using img univ
  have edge (t : ℝ) : f (⟨0,by simp⟩,t) = w t ∧ f (⟨1,by simp⟩,t) = d (w t) := by
    rcases le_total t 0 with h|h
    · rw [l _ h,l _ h]; exact lo t h
    · rw [r _ h,r _ h]; exact hi t h
  exact ⟨C.band f emb rg (fun t => (edge t).2.trans (congrArg d (edge t).1.symm))
    (by rw [show (fun t : ℝ => f (⟨0,by simp⟩,t)) = w from funext fun t => (edge t).1,line])⟩

/-- A properly projected crosscut gives all separation and tiling data.
No closed auxiliary curve or predetermined height function is used. -/
theorem ordered_of_projection {S : Type} [TopologicalSpace S] [T2Space S]
    {p : ℂ → S} (cov : IsCoveringMap p) {f : ℝ → S} (hf : Simple f)
    {u w : ℝ → ℂ} (cu : Continuous u) (pu : ∀ t, p (u t) = f t)
    (iu : Injective u) (d : ℂ ≃ₜ ℂ) (over : ∀ x, p (d x) = p x)
    (step : ∀ t, d (u t) = u (t+1)) (cw : Continuous w)
    (proper : IsClosedEmbedding (deckOrbitMap d ∘ w))
    (hit : ∀ t, u t ∈ range w ↔ t = 0)
    (cross : CrossesLocally (range f) (p '' range w)) :
    ∃ C : OrderedCut d, C.u = u ∧ C.F ⁻¹' {0} = range w := by
  have localQ : IsLocallyInjective (deckOrbitMap d) := by
    obtain ⟨q,_,_,eq,_⟩ := deckOrbit_factor cov d over
    intro x
    obtain ⟨U,op,hx,i⟩ := cov.isLocalHomeomorph.isLocallyInjective x
    exact ⟨U,op,hx,fun a ha b hb e => i ha hb
      ((eq a).symm.trans ((congrArg q e).trans (eq b)))⟩
  have free (i j : ℤ) (x : ℂ) (e : (d^i) x = (d^j) x) : i = j := by
    have a : (d^i : ℂ ≃ₜ ℂ) = (d^j : ℂ ≃ₜ ℂ) := by
      have eq := cov.eq_of_comp_eq (d^i).continuous (d^j).continuous
        (funext fun t => (deck_zpow_over d over i t).trans (deck_zpow_over d over j t).symm) x e
      exact Homeomorph.ext (congrFun eq)
    have same := iu ((deck_zpow_step d step i 0).symm.trans
      ((congrArg (fun e : ℂ ≃ₜ ℂ => e (u 0)) a).trans (deck_zpow_step d step j 0)))
    exact_mod_cast add_left_cancel same
  obtain ⟨hw,dis,lf⟩ := orbit_transversal free localQ cw proper
  obtain ⟨F,cf,side,z,l,r⟩ := orient_cut_side cov hf cu pu hw hit cross
  have center : F (u 0) = 0 := by change u 0 ∈ F ⁻¹' {0}; rw [z,hit]
  have line : IsPreconnected (F ⁻¹' {0}) := by rw [z]; exact isPreconnected_range cw
  have sep : Disjoint (F ⁻¹' {0}) (d '' (F ⁻¹' {0})) := by
    rw [z]
    have h := dis (show (0:ℤ) ≠ 1 by decide)
    dsimp only at h
    rw [zpow_zero,zpow_one,show (⇑(1 : ℂ ≃ₜ ℂ)) = id from rfl,image_id] at h
    exact h
  exact ⟨⟨u,step,F,cf,l,r,center,line,side,sep,by rw [z]; exact lf⟩,rfl,z⟩
end Surface.Curves
end
open Surface.Curves
#print axioms orbit_transversal
#print axioms proper_line_relative
#print axioms OrderedCut.band
#print axioms OrderedCut.of_halves
#print axioms ordered_of_projection
