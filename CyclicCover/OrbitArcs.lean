/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import CyclicCover.DeckHeight
public import CyclicCover.HalfStrip
public import Mathlib.Topology.Covering.Quotient
@[expose] public section
open Surface.Bigon Surface.Covering
open Set Function Topology
noncomputable section
namespace Surface.Curves

theorem orbit_covering {S : Type} [TopologicalSpace S] {p : ℂ → S}
    (cov : IsCoveringMap p) (d : ℂ ≃ₜ ℂ) (over : ∀ x, p (d x) = p x)
    {u : ℝ → ℂ} (iu : Injective u) (step : ∀ t, d (u t) = u (t+1)) :
    IsCoveringMap (deckOrbitMap d) := by
  let act : AddAction ℤ ℂ := {
    vadd := fun i z => (d^i) z
    zero_vadd := by intro z; change (d^(0:ℤ)) z = z; simp
    add_vadd := by intro i j z; change (d^(i+j)) z = (d^i) ((d^j) z); rw [zpow_add,Homeomorph.mul_apply] }
  have h : IsAddQuotientCoveringMap (deckOrbitMap d) ℤ := by
    refine ⟨isQuotientMap_quotient_mk',⟨fun i => (d^i).continuous⟩,?_,?_⟩
    · intro x y
      exact ⟨fun e => Quotient.exact (s:=deckOrbitRel d) e.symm,
        fun h => (Quotient.sound (s:=deckOrbitRel d) h).symm⟩
    · intro x
      obtain ⟨U,op,hx,inj⟩ := cov.isLocalHomeomorph.isLocallyInjective x
      refine ⟨U,op.mem_nhds hx,?_⟩
      rintro i ⟨_,⟨y,hy,rfl⟩,h⟩
      have e : (d^i) y = y := inj h hy (deck_zpow_over d over i y)
      have a := deck_eq_id_of_fixed cov _ (deck_zpow_over d over i) e (u 0)
      rw [deck_zpow_step d step] at a
      simpa using iu a
  exact h.isCoveringMap

theorem orbit_t2 (d : ℂ ≃ₜ ℂ) {h : ℂ → ℝ} (ch : Continuous h)
    (add : ∀ x, h (d x) = h x + 1) : T2Space (Quotient (deckOrbitRel d)) := by
  have op : IsOpenQuotientMap (deckOrbitMap d) :=
    ⟨isQuotientMap_quotient_mk'.surjective,continuous_quotient_mk',deckOrbitMap_open d⟩
  rw [t2Space_iff_of_isOpenQuotientMap op]
  let G (i : ℤ) := {p : ℂ × ℂ | (d^i) p.1 = p.2}
  have eq : {p : ℂ × ℂ | deckOrbitMap d p.1 = deckOrbitMap d p.2} = ⋃ i, G i := by
    ext p; rw [mem_iUnion]
    exact ⟨Quotient.exact (s:=deckOrbitRel d),Quotient.sound (s:=deckOrbitRel d)⟩
  have lf : LocallyFinite G := by
    let f := fun p : ℂ × ℂ => h p.2 - h p.1
    have cf : Continuous f := (ch.comp continuous_snd).sub (ch.comp continuous_fst)
    intro p
    refine ⟨f ⁻¹' Ioo (f p-1) (f p+1),
      cf.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),?_⟩
    apply (finite_Icc (⌊f p⌋-1) (⌊f p⌋+2)).subset
    rintro i ⟨⟨x,y⟩,e,b⟩
    change (d^i) x = y at e
    subst y
    change f p - 1 < h ((d^i) x) - h x ∧ h ((d^i) x) - h x < f p + 1 at b
    rw [height_iter d add] at b
    have l := Int.floor_le (f p)
    have r := Int.lt_floor_add_one (f p)
    constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;> linarith
  rw [eq]
  exact lf.isClosed_iUnion fun i => isClosed_eq ((d^i).continuous.comp continuous_fst) continuous_snd

/-- A locally finite, doubly infinite chain of compact arcs. Adjacent
arcs meet at the specified endpoint and other pairs do not intersect. -/
structure ArcChain (X : Type) [TopologicalSpace X] where
  a : ℤ → unitInterval → X
  cont : ∀ i, Continuous (a i)
  inj : ∀ i, Injective (a i)
  join : ∀ i, a i 1 = a (i+1) 0
  next : ∀ i s t, a i s = a (i+1) t → s = 1
  far : ∀ i j, i+2 ≤ j → Disjoint (range (a i)) (range (a j))
  lf : LocallyFinite fun i => range (a i)

namespace ArcChain
variable {X : Type} [TopologicalSpace X] (A : ArcChain X)
def time (i : ℤ) (s : unitInterval) : ℝ := i + s.val
theorem same (i j : ℤ) (s t : unitInterval) :
    A.a i s = A.a j t ↔ time i s = time j t := by
  have order (k m : ℤ) (lt : k < m) (x y : unitInterval) :
      A.a k x = A.a m y ↔ time k x = time m y := by
    unfold time
    by_cases e : m = k+1
    · subst m
      push_cast
      constructor
      · intro h
        have h1 := A.next k x y h
        subst x
        have h0 := A.inj (k+1) ((A.join k).symm.trans h)
        subst y; simp
      · intro h
        have h1 : x = 1 := Subtype.ext (show x.val = 1 by linarith [x.property.2,y.property.1])
        have h0 : y = 0 := Subtype.ext (show y.val = 0 by linarith [x.property.2,y.property.1])
        rw [h1,h0,A.join]
    · have gap : k+2 ≤ m := by omega
      have b : (k:ℝ)+2 ≤ m := by exact_mod_cast gap
      exact iff_of_false (fun h => disjoint_left.mp (A.far _ _ gap)
        (mem_range_self x) ⟨y,h.symm⟩) (by linarith [x.property.2,y.property.1])
  rcases lt_trichotomy i j with h|h|h
  · exact order i j h s t
  · subst j; simp [time,(A.inj i).eq_iff,Subtype.ext_iff]
  · exact eq_comm.trans ((order j i h t s).trans eq_comm)

def path (t : ℝ) := A.a ⌊t⌋ ⟨Int.fract t,Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
theorem decompose (t : ℝ) : time ⌊t⌋ ⟨Int.fract t,Int.fract_nonneg t,(Int.fract_lt_one t).le⟩ = t :=
  Int.floor_add_fract t
theorem eval (i : ℤ) (s : unitInterval) : A.path (time i s) = A.a i s :=
  (A.same _ _ _ _).mpr (decompose _)
theorem path_injective : Injective A.path := by
  intro x y e
  exact (decompose x).symm.trans (((A.same _ _ _ _).mp e).trans (decompose y))

theorem path_closed [T2Space X] : IsClosedMap A.path := by
  intro K hk
  have eq : A.path '' K = ⋃ i, A.a i '' (time i ⁻¹' K) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mem_iUnion.mpr ⟨⌊t⌋,⟨Int.fract t,Int.fract_nonneg t,(Int.fract_lt_one t).le⟩,
        by rw [mem_preimage,decompose]; exact ht,rfl⟩
    · intro h
      obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp h
      exact ⟨time i s,hs,A.eval i s⟩
  rw [eq]
  apply (A.lf.subset (fun i => image_subset_range _ _)).isClosed_iUnion
  intro i
  exact (A.cont i).isClosedMap _ (hk.preimage (continuous_const.add continuous_subtypeVal))

theorem path_continuous : Continuous A.path := by
  let J := fun i : ℤ => Icc (i:ℝ) (i+1)
  have lf : LocallyFinite J := by
    apply (Tiling.tile_lf.preimage_continuous
      (show Continuous (fun t : ℝ => (t,(0:ℝ))) from continuous_id.prodMk continuous_const)).subset
    intro i t ht
    exact ⟨(⟨t-i,sub_nonneg.mpr ht.1,by linarith [ht.2]⟩,0),by simp [Tiling.tile]⟩
  apply lf.continuous _ (fun i => isClosed_Icc)
  · intro i
    rw [continuousOn_iff_continuous_domRestrict]
    let r : J i → unitInterval := fun t => ⟨t.val-i,sub_nonneg.mpr t.property.1,
      by linarith [t.property.2]⟩
    have cr : Continuous r := (continuous_subtypeVal.sub continuous_const).subtype_mk _
    exact ((A.cont i).comp cr).congr (fun t => by
      change A.a i (r t) = A.path t
      rw [← A.eval]; simp [r,time])
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⌊x⌋,Int.floor_le x,(Int.lt_floor_add_one x).le⟩

theorem embedded [T2Space X] : IsClosedEmbedding A.path :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap A.path_continuous A.path_injective A.path_closed
end ArcChain

/-- Lift a proper arc chain through the core of the cyclic quotient.
The intersection condition is imposed entirely downstairs. -/
theorem lift_chain {d : ℂ ≃ₜ ℂ} [T2Space (Quotient (deckOrbitRel d))]
    (cov : IsCoveringMap (deckOrbitMap d))
    {u : ℝ → ℂ} (cu : Continuous u) (iu : Injective u) (step : ∀ t, d (u t) = u (t+1))
    (A : ArcChain (Quotient (deckOrbitRel d)))
    (center : A.path 0 = deckOrbitMap d (u 0))
    (once : ∀ t, A.path t ∈ range (deckOrbitMap d ∘ u) → t = 0)
    (cross : CrossesLocally (range (deckOrbitMap d ∘ u)) (range A.path)) :
    ∃ (w : ℝ → ℂ) (C : OrderedCut d), IsClosedEmbedding w ∧
      deckOrbitMap d ∘ w = A.path ∧ w 0 = u 0 ∧ C.u = u ∧ C.F ⁻¹' {0} = range w := by
  let q := deckOrbitMap d
  have ov (x : ℂ) : q (d x) = q x :=
    (Quotient.sound (s:=deckOrbitRel d) (a:=x) ⟨1,by simp⟩).symm
  have hf : Simple (q ∘ u) := by
    refine ⟨cov.continuous.comp cu,deckOrbitMap_period d step,?_⟩
    intro s t e
    obtain ⟨i,hi⟩ := (show ∃ i : ℤ, (d^i) (u t) = u s from Quotient.exact e.symm)
    rw [deck_zpow_step d step] at hi
    exact ⟨i,(iu hi).symm⟩
  obtain ⟨W,⟨w0,wp⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (⟨A.path,A.path_continuous⟩ : C(ℝ,Quotient (deckOrbitRel d))) 0 (u 0) center.symm
  have eq : q ∘ W = A.path := wp
  have proper : IsClosedEmbedding (q ∘ W) := eq.symm ▸ A.embedded
  have hit (t : ℝ) : u t ∈ range W ↔ t = 0 := by
    constructor
    · rintro ⟨s,hs⟩
      have h : s = 0 := once s ⟨t,(congrArg q hs.symm).trans (congrFun eq s)⟩
      subst s; exact iu (hs.symm.trans w0)
    · rintro rfl; exact ⟨0,w0⟩
  have cr : CrossesLocally (range (q ∘ u)) (q '' range W) := by
    rw [← range_comp,eq]; exact cross
  obtain ⟨C,hc,hz⟩ := ordered_of_projection cov hf cu (fun _ => rfl) iu d ov step
    W.continuous proper hit cr
  have emb : IsClosedEmbedding W := by
    have z : IsClosed (range W) := by rw [← hz]; exact isClosed_singleton.preimage C.cont
    exact ⟨IsEmbedding.of_comp W.continuous cov.continuous proper.isEmbedding,z⟩
  exact ⟨W,C,emb,eq,w0,hc,hz⟩

/-- Trim successive overlapping compact arcs at their first contact.
No transversality, finiteness of adjacent intersections or PL condition. -/
theorem trim_chain {X : Type} [TopologicalSpace X] [T2Space X]
    (a : ℤ → unitInterval → X) (ca : ∀ i, Continuous (a i)) (ia : ∀ i, Injective (a i))
    (near : ∀ i, (range (a i) ∩ range (a (i+1))).Nonempty)
    (order : ∀ i s t, a i s ∈ range (a (i-1)) → a i t ∈ range (a (i+1)) → s < t)
    (far : ∀ i j, i+2 ≤ j → Disjoint (range (a i)) (range (a j)))
    (lf : LocallyFinite fun i => range (a i)) :
    ∃ A : ArcChain X, ∀ i, range (A.a i) ⊆ range (a i) := by
  classical
  have ex (i : ℤ) : ∃ t, IsLeast (a i ⁻¹' range (a (i+1))) t := by
    apply (((isCompact_range (ca (i+1))).isClosed.preimage (ca i)).isCompact.exists_isLeast)
    obtain ⟨_,⟨s,rfl⟩,h⟩ := near i
    exact ⟨s,h⟩
  choose e he using ex
  have ex' (i : ℤ) : ∃ t, a i t = a (i-1) (e (i-1)) := by
    have h : a (i-1) (e (i-1)) ∈ range (a (i-1+1)) := (he (i-1)).1
    rwa [sub_add_cancel] at h
  choose b hb using ex'
  have lt (i : ℤ) : b i < e i := order i _ _ ⟨_,(hb i).symm⟩ (he i).1
  let r (i : ℤ) := Icc.convexComb (b i) (e i)
  have ir (i : ℤ) : Injective (r i) := by
    intro s t eq
    have h := congrArg Subtype.val eq
    simp only [r,Icc.coe_convexComb] at h
    have k : (b i).val < (e i).val := lt i
    apply Subtype.ext
    apply (mul_right_cancel₀ (sub_pos.mpr k).ne')
    linarith
  have sub (i : ℤ) : range (a i ∘ r i) ⊆ range (a i) := range_comp_subset_range _ _
  refine ⟨⟨fun i => a i ∘ r i,fun i => (ca i).comp (Icc.continuous_convexComb _ _),
    fun i => (ia i).comp (ir i),?_,?_,fun i j h => (far i j h).mono (sub i) (sub j),
    lf.subset sub⟩,sub⟩
  · intro i
    simpa [r] using (hb (i+1)).symm
  · intro i s t eq
    have le : e i ≤ r i s := (he i).2 (show a i (r i s) ∈ range (a (i+1)) from
      ⟨r (i+1) t,eq.symm⟩)
    apply ir i
    exact (le_antisymm (Icc.convexComb_le (lt i).le s) le).trans (Icc.convexComb_one _ _).symm

/-- Testing one point of each ray suffices to orient the full cut. -/
theorem sign_rays {v : ℝ → ℝ} (c : Continuous v) (zero : ∀ t, v t = 0 ↔ t = 0)
    (neg : v (-1) < 0) (pos : 0 < v 1) (t : ℝ) : 0 ≤ v t ↔ 0 ≤ t := by
  constructor
  · intro h
    by_contra! ht
    obtain ⟨s,hs,e⟩ := isPreconnected_Iio.intermediate_value
      (show (-1:ℝ) ∈ Iio 0 from neg_one_lt_zero) ht c.continuousOn
      (show (0:ℝ) ∈ _ from ⟨neg.le,h⟩)
    exact (show s < 0 from hs).ne ((zero s).mp e)
  · intro h
    rcases h.eq_or_lt with e|e
    · rw [← e,(zero 0).mpr rfl]
    by_contra! ht
    obtain ⟨s,hs,a⟩ := isPreconnected_Ioi.intermediate_value
      (show t ∈ Ioi 0 from e) one_pos c.continuousOn (show (0:ℝ) ∈ _ from ⟨ht.le,pos.le⟩)
    exact (show 0 < s from hs).ne' ((zero s).mp a)

theorem fundamental_of_chain {d : ℂ ≃ₜ ℂ} [T2Space (Quotient (deckOrbitRel d))]
    (cov : IsCoveringMap (deckOrbitMap d))
    {u : ℝ → ℂ} (cu : Continuous u) (iu : Injective u) (step : ∀ t, d (u t) = u (t+1))
    (A : ArcChain (Quotient (deckOrbitRel d)))
    (center : A.path 0 = deckOrbitMap d (u 0))
    (once : ∀ t, A.path t ∈ range (deckOrbitMap d ∘ u) → t = 0)
    (cross : CrossesLocally (range (deckOrbitMap d ∘ u)) (range A.path))
    {H : ℂ → ℝ} (ch : Continuous H) (oh : IsOpenMap H)
    (zero : ∀ x, H x = 0 ↔ x ∈ range u)
    (pres : ∀ x, 0 ≤ H (d x) ↔ 0 ≤ H x)
    (neg : ∃ x, deckOrbitMap d x = A.path (-1) ∧ H x < 0)
    (pos : ∃ x, deckOrbitMap d x = A.path 1 ∧ 0 < H x) :
    Nonempty (FundamentalBand d) := by
  obtain ⟨w,C,ew,eq,w0,axis,line⟩ := lift_chain cov cu iu step A center once cross
  have hf : Simple (deckOrbitMap d ∘ u) := by
    refine ⟨cov.continuous.comp cu,deckOrbitMap_period d step,?_⟩
    intro s t e
    obtain ⟨i,hi⟩ := (show ∃ i : ℤ, (d^i) (u t) = u s from Quotient.exact e.symm)
    rw [deck_zpow_step d step] at hi
    exact ⟨i,(iu hi).symm⟩
  have eu := hf.lift_closed_embedding cov cu (fun _ => rfl) iu
  have constant (x y : ℂ) (e : deckOrbitMap d x = deckOrbitMap d y) :
      0 ≤ H x ↔ 0 ≤ H y := by
    obtain ⟨i,rfl⟩ := (show ∃ i : ℤ, (d^i) x = y from Quotient.exact e)
    clear e
    induction i using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm,zpow_add,zpow_one,Homeomorph.mul_apply,pres]; exact ih
    | pred n ih =>
      rw [sub_eq_neg_add,zpow_add,zpow_neg_one,Homeomorph.mul_apply,Homeomorph.inv_apply,
        ← pres (d.symm _),d.apply_symm_apply]
      exact ih
  have zw (t : ℝ) : H (w t) = 0 ↔ t = 0 := by
    rw [zero]
    constructor
    · rintro ⟨s,h⟩
      exact once t ⟨s,(congrArg (deckOrbitMap d) h).trans (congrFun eq t)⟩
    · rintro rfl; exact ⟨0,w0.symm⟩
  obtain ⟨x,hx,n⟩ := neg
  obtain ⟨y,hy,p⟩ := pos
  have n' : H (w (-1)) < 0 := lt_of_not_ge fun h =>
    n.not_ge ((constant x _ (hx.trans (congrFun eq _).symm)).mpr h)
  have p' : 0 < H (w 1) := lt_of_le_of_ne
    ((constant y _ (hy.trans (congrFun eq _).symm)).mp p.le)
    (fun h => one_ne_zero ((zw 1).mp h.symm))
  have ray := sign_rays (ch.comp ew.continuous) zw n' p'
  exact C.fundamental (by rwa [axis]) ew line.symm (by rwa [axis]) ch oh
    (by rwa [axis]) ray (fun t => (pres _).trans (ray t))
end Surface.Curves
end
open Surface.Curves
#print axioms orbit_covering
#print axioms orbit_t2
#print axioms ArcChain.embedded
#print axioms trim_chain
#print axioms lift_chain
#print axioms fundamental_of_chain
