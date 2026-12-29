/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Intersection.CrossingFiniteness

@[expose] public section
open Surface.Curves
/-! # Returning lifted arcs on arbitrary topological surfaces

The order-theoretic part of the original sphere return argument, without
the sphere parity lemma. The condition of two distinct crossings is
explicit. The proof uses neither a complex structure nor uniformization.
-/
open Set Function Surface Thurston Topology Filter
open scoped unitInterval
noncomputable section
namespace Surface.Bigon

variable {S : Type} [TopologicalSpace S] [T2Space S] {D : Set S} {f : ℝ → S}

/-- The meeting times in an open parameter interval. -/
def surfaceHits (f : ℝ → S) (D : Set S) (a b : ℝ) : Set ℝ := Ioo a b ∩ f ⁻¹' D

/-- Local finiteness of the times at which a lifted parameter meets D,
including intervals much longer than one period. -/
theorem _root_.Surface.Curves.Simple.surface_finite_hits (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (cross : CrossesLocally (range f) D) (a b : ℝ) : (surfaceHits f D a b).Finite := by
  have fin : (Icc a b ∩ f ⁻¹' D).Finite := by
    apply (isCompact_Icc.inter_right (((isCompact_iff_compactSpace.mpr hd.some.symm.compactSpace).isClosed).preimage hf.cont)).finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro t ht
    obtain ⟨W,wo,we⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp cross.discrete
      (f t) ⟨mem_range_self _,ht.2⟩
    obtain ⟨V,vo,vt,vi⟩ := hf.cover.isLocalHomeomorph.isLocallyInjective t
    have wt : f t ∈ W :=
      (show f t ∈ W ∩ (range f ∩ D) by rw [we]; exact mem_singleton _).1
    refine ⟨V ∩ f ⁻¹' W,vo.inter (wo.preimage hf.cont),Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨⟨vt,wt⟩,ht⟩)⟩
    rintro s ⟨⟨sv,sw⟩,_,sd⟩
    have hw : f s ∈ W ∩ (range f ∩ D) := ⟨sw,mem_range_self _,sd⟩
    rw [we,mem_singleton_iff] at hw
    exact vi sv vt (Subtype.ext hw)
  exact fin.subset (fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩)

omit [T2Space S] in
/-- An interval between successive meetings has length less than a
period whenever the projected intersection has at least two points. -/
theorem _root_.Surface.Curves.Simple.surface_gap_lt_period (hf : Simple f) (two : (range f ∩ D).Nontrivial)
    {a b : ℝ} (ab : a < b) (empty : ∀ t ∈ Ioo a b, f t ∉ D) :
    b < a + 1 ∧ f a ≠ f b := by
  obtain ⟨_,⟨⟨s,rfl⟩,sd⟩,ne⟩ := two.exists_ne (f a)
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (zero_lt_one : (0:ℝ) < 1) s a
  have eq := (hf.period.zsmul k).sub_eq s
  have turn : a < s - k • (1:ℝ) :=
    hk.1.lt_of_ne (fun h => ne (eq.symm.trans (congrArg f h.symm)))
  have lt : b < a + 1 := by
    by_contra! large
    exact empty _ ⟨turn,hk.2.trans_le large⟩ (eq.symm ▸ sd)
  refine ⟨lt,?_⟩
  intro e
  obtain ⟨n,hn⟩ := hf.inj b a e.symm
  have lo : (0:ℤ) < n := by
    have : (0:ℝ) < n := by linarith
    exact_mod_cast this
  have hi : n < 1 := by
    have : (n:ℝ) < 1 := by linarith
    exact_mod_cast this
  omega

/-- The minimal-return argument is purely order-theoretic. The relation
may encode membership of two lifts in the same component. It suffices
that a different interior label occurs twice in the same interval. -/
theorem surface_innermost_return (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (cross : CrossesLocally (range f) D) (two : (range f ∩ D).Nontrivial)
    (R : ℝ → ℝ → Prop) (symm : ∀ s t, R s t → R t s)
    (repeatHit : ∃ a b, a < b ∧ f a ∈ D ∧ f b ∈ D ∧ R a b)
    (paired : ∀ a b, a < b → f a ∈ D → f b ∈ D → R a b →
      ∀ c ∈ Ioo a b, f c ∈ D → ¬R a c →
        ∃ d ∈ Ioo a b, f d ∈ D ∧ c ≠ d ∧ R c d) :
    ∃ a b, a < b ∧ f a ∈ D ∧ f b ∈ D ∧ R a b ∧ (∀ t ∈ Ioo a b, f t ∉ D) ∧
      b < a + 1 ∧ f a ≠ f b := by
  classical
  let good (n : ℕ) := ∃ a b, a < b ∧ f a ∈ D ∧ f b ∈ D ∧ R a b ∧ (surfaceHits f D a b).ncard = n
  have ex : ∃ n, good n := by
    obtain ⟨a,b,ab,ad,bd,rel⟩ := repeatHit
    exact ⟨_,a,b,ab,ad,bd,rel,rfl⟩
  obtain ⟨a,b,ab,ad,bd,rel,num⟩ := Nat.find_spec ex
  have minimal (s t : ℝ) (st : s < t) (sd : f s ∈ D) (td : f t ∈ D) (rst : R s t)
      (as' : a ≤ s) (tb : t < b) : False := by
    have sub : surfaceHits f D s t ⊆ surfaceHits f D a b :=
      fun _ h => ⟨⟨as'.trans_lt h.1.1,h.1.2.trans tb⟩,h.2⟩
    have strict : surfaceHits f D s t ⊂ surfaceHits f D a b := (ssubset_iff_of_subset sub).mpr
      ⟨t,⟨⟨as'.trans_lt st,tb⟩,td⟩,fun h => lt_irrefl _ h.1.2⟩
    have lower : Nat.find ex ≤ (surfaceHits f D s t).ncard :=
      Nat.find_min' ex ⟨s,t,st,sd,td,rst,rfl⟩
    exact (ncard_lt_ncard strict (hf.surface_finite_hits hd cross a b)).not_ge (num ▸ lower)
  have empty : ∀ c ∈ Ioo a b, f c ∉ D := by
    intro c hc cd
    by_cases ac : R a c
    · exact minimal a c hc.1 ad cd ac le_rfl hc.2
    obtain ⟨d,h,dd,ne,rc⟩ := paired a b ab ad bd rel c hc cd ac
    rcases ne.lt_or_gt with lt|lt
    · exact minimal c d lt cd dd rc hc.1.le h.2
    · exact minimal d c lt dd cd (symm _ _ rc) h.1.le hc.2
  exact ⟨a,b,ab,ad,bd,rel,empty,hf.surface_gap_lt_period two ab empty⟩

private theorem another_interior_zero {F : ℝ → ℝ} (cf : Continuous F) {a b c : ℝ}
    (hc : c ∈ Ioo a b) (zc : F c = 0) (pa : 0 < F a) (pb : 0 < F b)
    (neg : ∃ᶠ t in 𝓝 c, F t < 0) :
    ∃ d ∈ Ioo a b, c ≠ d ∧ F d = 0 := by
  obtain ⟨s,ns,hs⟩ := (neg.and_eventually (isOpen_Ioo.eventually_mem hc)).exists
  have ne : s ≠ c := fun h => ns.ne (h.symm ▸ zc)
  rcases ne.lt_or_gt with sc|cs
  · obtain ⟨d,hd,zd⟩ := intermediate_value_Icc' hs.1.le cf.continuousOn
      (show 0 ∈ Icc (F s) (F a) from ⟨ns.le,pa.le⟩)
    have ad : a < d := hd.1.lt_of_ne (fun h => pa.ne' (h.symm ▸ zd))
    exact ⟨d,⟨ad,hd.2.trans_lt hs.2⟩,(hd.2.trans_lt sc).ne',zd⟩
  · obtain ⟨d,hd,zd⟩ := intermediate_value_Icc hs.2.le cf.continuousOn
      (show 0 ∈ Icc (F s) (F b) from ⟨ns.le,pb.le⟩)
    have db : d < b := hd.2.lt_of_ne (fun h => pb.ne' (h ▸ zd))
    exact ⟨d,⟨hs.1.trans_le hd.1,db⟩,(cs.trans_le hd.1).ne,zd⟩

variable {T ι : Type} [TopologicalSpace T]
  {u : ℝ → T} {π : T → S}

theorem surface_paired_interior {signFn : T → ℝ} (cs : Continuous signFn) (cu : Continuous u)
    {H : Set T} (conn : IsPreconnected H) (off : ∀ x ∈ H, signFn x ≠ 0)
    {a b c : ℝ} (ha : u a ∈ H) (hb : u b ∈ H) (hc : c ∈ Ioo a b) (zc : signFn (u c) = 0)
    (signs : (∃ᶠ s in 𝓝 c, signFn (u s) < 0) ∧ (∃ᶠ s in 𝓝 c, 0 < signFn (u s))) :
    ∃ d ∈ Ioo a b, c ≠ d ∧ signFn (u d) = 0 := by
  rcases (off _ ha).lt_or_gt with neg|pos
  · have neg' : signFn (u b) < 0 := by
      by_contra! nonneg
      obtain ⟨z,hz,zero⟩ := conn.intermediate_value ha hb cs.continuousOn
        (show 0 ∈ Icc (signFn (u a)) (signFn (u b)) from ⟨neg.le,nonneg⟩)
      exact off z hz zero
    obtain ⟨d,hd,ne,zd⟩ := another_interior_zero (cs.comp cu).neg hc
      (show -signFn (u c) = 0 by simp [zc]) (neg_pos.mpr neg) (neg_pos.mpr neg')
      (signs.2.mono (fun _ h => neg_lt_zero.mpr h))
    exact ⟨d,hd,ne,neg_eq_zero.mp zd⟩
  · have pos' : 0 < signFn (u b) := by
      by_contra! nonpos
      obtain ⟨z,hz,zero⟩ := conn.intermediate_value hb ha cs.continuousOn
        (show 0 ∈ Icc (signFn (u b)) (signFn (u a)) from ⟨nonpos,pos.le⟩)
      exact off z hz zero
    exact another_interior_zero (cs.comp cu) hc zc pos pos' signs.1

/-- Repeated hits of one line yield consecutive meetings on a common
line, with no intervening meeting of any line. Duplicate indices for
the same line are allowed. -/
theorem surface_return_gap_of_lines (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (cross : CrossesLocally (range f) D) (cu : Continuous u) (proj : ∀ t, π (u t) = f t)
    (L : ι → Set T) (signFn : ι → T → ℝ) (cs : ∀ i, Continuous (signFn i))
    (zero : ∀ i x, x ∈ L i ↔ signFn i x = 0) (apart : ∀ i j, L i = L j ∨ Disjoint (L i) (L j))
    (conn : ∀ i, IsPreconnected (L i)) (fiber : π ⁻¹' D = ⋃ i, L i)
    (signs : ∀ i t, u t ∈ L i → (∃ᶠ s in 𝓝 t, signFn i (u s) < 0) ∧ (∃ᶠ s in 𝓝 t, 0 < signFn i (u s)))
    (two : (range f ∩ D).Nontrivial)
    (repeatHit : ∃ i a b, a ≠ b ∧ u a ∈ L i ∧ u b ∈ L i) :
    ∃ i a b, a < b ∧ u a ∈ L i ∧ u b ∈ L i ∧ (∀ t ∈ Ioo a b, f t ∉ D) ∧
      b < a + 1 ∧ f a ≠ f b := by
  have hit (t : ℝ) : f t ∈ D ↔ ∃ i, u t ∈ L i := by
    rw [← proj t,← mem_preimage,fiber,mem_iUnion]
  let R (a b : ℝ) := ∃ i, u a ∈ L i ∧ u b ∈ L i
  have flip (a b : ℝ) : R a b → R b a := by
    rintro ⟨i,ia,ib⟩
    exact ⟨i,ib,ia⟩
  have twice : ∃ a b, a < b ∧ f a ∈ D ∧ f b ∈ D ∧ R a b := by
    obtain ⟨i,a,b,ne,ia,ib⟩ := repeatHit
    have ad := (hit a).mpr ⟨i,ia⟩
    have bd := (hit b).mpr ⟨i,ib⟩
    rcases ne.lt_or_gt with h|h
    · exact ⟨a,b,h,ad,bd,i,ia,ib⟩
    · exact ⟨b,a,h,bd,ad,i,ib,ia⟩
  have pair : ∀ a b, a < b → f a ∈ D → f b ∈ D → R a b →
      ∀ c ∈ Ioo a b, f c ∈ D → ¬R a c →
        ∃ d ∈ Ioo a b, f d ∈ D ∧ c ≠ d ∧ R c d := by
    rintro a b _ _ _ ⟨i,ia,ib⟩ c hc cd diff
    obtain ⟨j,jc⟩ := (hit c).mp cd
    have dis : Disjoint (L i) (L j) := (apart i j).resolve_left
      (fun eq => diff ⟨j,eq ▸ ia,jc⟩)
    have off (x) (hx : x ∈ L i) : signFn j x ≠ 0 :=
      fun h => disjoint_left.mp dis hx ((zero j x).mpr h)
    obtain ⟨d,dd,ne,zd⟩ := surface_paired_interior (cs j) cu (conn i) off ia ib hc
      ((zero _ _).mp jc) (signs j c jc)
    have jd := (zero j _).mpr zd
    exact ⟨d,dd,(hit d).mpr ⟨j,jd⟩,ne,j,jc,jd⟩
  obtain ⟨a,b,ab,_,_,⟨i,ia,ib⟩,clear,lt,ne⟩ :=
    surface_innermost_return hf hd cross two R flip twice pair
  exact ⟨i,a,b,ab,ia,ib,clear,lt,ne⟩


end Surface.Bigon
end
