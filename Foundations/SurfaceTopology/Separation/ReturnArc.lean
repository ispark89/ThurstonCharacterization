/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.ReturnGap

@[expose] public section
open Surface.Bigon Surface.Curves
/-! # Returning excursions between lifts of a circle

A continuous real function cutting out a lifted line has constant
strict sign on any disjoint connected line. A sign-changing hit inside
a return interval therefore has a partner there. The innermost-return
lemma then produces a simple projected arc in one complementary side,
whose two lifted ends belong to a common line.
-/
open Set Function Surface Thurston Thurston.Sphere Topology Filter
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Separation
open Pants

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

variable {T ι : Type} [TopologicalSpace T] {D : Set Y} {f : ℝ → Y}
  {u : ℝ → T} {π : T → Y}

private theorem paired_interior {signFn : T → ℝ} (cs : Continuous signFn) (cu : Continuous u)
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
theorem return_gap_of_lines (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (cross : CrossesLocally (range f) D) (cu : Continuous u) (proj : ∀ t, π (u t) = f t)
    (L : ι → Set T) (signFn : ι → T → ℝ) (cs : ∀ i, Continuous (signFn i))
    (zero : ∀ i x, x ∈ L i ↔ signFn i x = 0) (apart : ∀ i j, L i = L j ∨ Disjoint (L i) (L j))
    (conn : ∀ i, IsPreconnected (L i)) (fiber : π ⁻¹' D = ⋃ i, L i)
    (signs : ∀ i t, u t ∈ L i → (∃ᶠ s in 𝓝 t, signFn i (u s) < 0) ∧ (∃ᶠ s in 𝓝 t, 0 < signFn i (u s)))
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
  have two : (range f ∩ D).Nontrivial := by
    obtain ⟨n,hn⟩ := cross.even hf.circle hd
    have fin := cross.finite (closed_of_circle hf.circle).isCompact (closed_of_circle hd).isCompact
    obtain ⟨a,_,_,ad,_⟩ := twice
    have pos := (ncard_pos fin).mpr ⟨_,mem_range_self a,ad⟩
    obtain ⟨s,t,hs,ht,ne⟩ := (one_lt_ncard_iff fin).mp (by omega)
    exact ⟨s,hs,t,ht,ne⟩
  have pair : ∀ a b, a < b → f a ∈ D → f b ∈ D → R a b →
      ∀ c ∈ Ioo a b, f c ∈ D → ¬R a c →
        ∃ d ∈ Ioo a b, f d ∈ D ∧ c ≠ d ∧ R c d := by
    rintro a b _ _ _ ⟨i,ia,ib⟩ c hc cd diff
    obtain ⟨j,jc⟩ := (hit c).mp cd
    have dis : Disjoint (L i) (L j) := (apart i j).resolve_left
      (fun eq => diff ⟨j,eq ▸ ia,jc⟩)
    have off (x) (hx : x ∈ L i) : signFn j x ≠ 0 :=
      fun h => disjoint_left.mp dis hx ((zero j x).mpr h)
    obtain ⟨d,dd,ne,zd⟩ := paired_interior (cs j) cu (conn i) off ia ib hc
      ((zero _ _).mp jc) (signs j c jc)
    have jd := (zero j _).mpr zd
    exact ⟨d,dd,(hit d).mpr ⟨j,jd⟩,ne,j,jc,jd⟩
  obtain ⟨a,b,ab,_,_,⟨i,ia,ib⟩,clear,lt,ne⟩ :=
    innermost_return hf hd cross two R flip twice pair
  exact ⟨i,a,b,ab,ia,ib,clear,lt,ne⟩

/-- Project the innermost return and retain the witness upstairs.
The whole open subarc lies on one side of the reference circle. -/
theorem return_arc (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (cross : CrossesLocally (range f) D) (cu : Continuous u) (proj : ∀ t, π (u t) = f t)
    (L : ι → Set T) (signFn : ι → T → ℝ) (cs : ∀ i, Continuous (signFn i))
    (zero : ∀ i x, x ∈ L i ↔ signFn i x = 0) (apart : ∀ i j, L i = L j ∨ Disjoint (L i) (L j))
    (conn : ∀ i, IsPreconnected (L i)) (fiber : π ⁻¹' D = ⋃ i, L i)
    (signs : ∀ i t, u t ∈ L i → (∃ᶠ s in 𝓝 t, signFn i (u s) < 0) ∧ (∃ᶠ s in 𝓝 t, 0 < signFn i (u s)))
    (repeatHit : ∃ i a b, a ≠ b ∧ u a ∈ L i ∧ u b ∈ L i) :
    ∃ (α : I → Y) (β : I → T) (H : Set T) (p : Y), Continuous α ∧ Injective α ∧
      range α ⊆ range f ∧ α 0 ∈ D ∧ α 1 ∈ D ∧ p ∈ Dᶜ ∧
      (∀ t : I, t ≠ 0 → t ≠ 1 → α t ∈ side D p) ∧ Continuous β ∧
      (∀ t, π (β t) = α t) ∧ IsPreconnected H ∧ β 0 ∈ H ∧ β 1 ∈ H ∧ π '' H ⊆ D := by
  obtain ⟨i,a,b,ab,ia,ib,clear,lt,_⟩ := return_gap_of_lines hf hd cross cu proj
    L signFn cs zero apart conn fiber signs repeatHit
  let k (t : I) := a + (t : ℝ) * (b-a)
  have ck : Continuous k := continuous_const.add (continuous_subtypeVal.mul continuous_const)
  have k0 : k 0 = a := by simp [k]
  have k1 : k 1 = b := by simp [k]
  have mono : StrictMono k := fun s t h =>
    add_lt_add_right (mul_lt_mul_of_pos_right (show (s:ℝ) < (t:ℝ) from h) (sub_pos.mpr ab)) a
  have bounds (t : I) : k t ∈ Icc a b := by
    rw [← k0,← k1]
    exact ⟨mono.monotone (unitInterval.nonneg _),mono.monotone (unitInterval.le_one _)⟩
  have inj : Injective (f ∘ k) := by
    intro t s eq
    obtain ⟨n,hn⟩ := hf.inj (k t) (k s) eq
    have lo : (-1:ℤ) < n := by
      have : (-1:ℝ) < n := by linarith [(bounds t).1,(bounds s).2]
      exact_mod_cast this
    have hi : n < 1 := by
      have : (n:ℝ) < 1 := by linarith [(bounds s).1,(bounds t).2]
      exact_mod_cast this
    have n0 : n = 0 := by omega
    exact mono.injective (by simpa [n0] using hn)
  have maps : π '' L i ⊆ D := by
    rw [image_subset_iff,fiber]
    exact subset_iUnion L i
  have ends (t : ℝ) (h : u t ∈ L i) : f t ∈ D := maps ⟨_,h,proj _⟩
  obtain ⟨c,hc⟩ := exists_between ab
  have sub : f '' Ioo a b ⊆ Dᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact clear _ ht
  have comp : f '' Ioo a b ⊆ side D (f c) :=
    (isPreconnected_Ioo.image f hf.cont.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hc) sub
  refine ⟨f ∘ k,u ∘ k,L i,f c,hf.cont.comp ck,inj,?_,?_,?_,clear c hc,?_,cu.comp ck,
    fun t => proj _,conn i,?_,?_,maps⟩
  · rintro _ ⟨t,rfl⟩
    exact mem_range_self _
  · rw [comp_apply,k0]; exact ends a ia
  · rw [comp_apply,k1]; exact ends b ib
  · intro t t0 t1
    apply comp
    refine ⟨k t,?_,rfl⟩
    rw [← k0,← k1]
    exact ⟨mono (lt_of_le_of_ne (unitInterval.nonneg t) t0.symm),
      mono (lt_of_le_of_ne (unitInterval.le_one t) t1)⟩
  · rw [comp_apply,k0]; exact ia
  · rw [comp_apply,k1]; exact ib

end Surface.Separation
end
