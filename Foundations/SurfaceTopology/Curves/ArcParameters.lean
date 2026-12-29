/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Representatives.GeodesicCurves

@[expose] public section
open HyperbolicSurface.Representatives
/-! # Arcs of a Jordan curve in periodic parameters -/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Curves
variable {C : Set Y} {f : ℝ → Y} {α : I → Y}

private theorem window_inj (hf : Simple f) (a : ℝ) : InjOn f (Ico a (a+1)) := by
  intro u hu v hv eq
  obtain ⟨n,hn⟩ := hf.inj u v eq
  have low : (-1:ℤ) < n := by
    have : (-1:ℝ) < n := by linarith [hu.1,hv.2]
    exact_mod_cast this
  have high : n < 1 := by
    have : (n:ℝ) < 1 := by linarith [hu.2,hv.1]
    exact_mod_cast this
  have n0 : n = 0 := by omega
  simpa [n0] using hn

/-- The remaining part of one period parametrizes the complementary open arc. -/
theorem Simple.interval_complement (hf : Simple f) {a b : ℝ} (ab : a < b) (ba : b < a+1) :
    f '' Ioo b (a+1) = range f \ f '' Icc a b := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨mem_range_self _,?_⟩
    rintro ⟨s,hs,eq⟩
    exact (hs.2.trans_lt ht.1).ne (window_inj hf a ⟨hs.1,hs.2.trans_lt ba⟩
      ⟨(ab.trans ht.1).le,ht.2⟩ eq)
  · rintro ⟨⟨s,rfl⟩,hm⟩
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (zero_lt_one : (0:ℝ)<1) s a
    have eq := (hf.period.zsmul k).sub_eq s
    refine ⟨_,⟨?_,hk.2⟩,eq⟩
    by_contra! le
    exact hm ⟨_,⟨hk.1,le⟩,eq⟩

/-- Lift an embedded arc in a simple loop. Its lift is strictly monotone in
one of the two orientations, and its length in parameters is less than one. -/
theorem Simple.arc_parameters (hf : Simple f) (ca : Continuous α) (ia : Injective α)
    (sub : range α ⊆ range f) :
    ∃ a b : ℝ, a < b ∧ b < a+1 ∧ f '' Icc a b = range α ∧
      {f a, f b} = ({α 0,α 1} : Set Y) ∧ f '' Ioo a b = range α \ {α 0,α 1} ∧
      f '' Ioo b (a+1) = range f \ range α := by
  let g := Set.IccExtend (show (0:ℝ) ≤ 1 from zero_le_one) α
  have ge (z : I) : g z.val = α z := Set.IccExtend_of_mem _ _ z.property
  have gs : range g ⊆ range f := by unfold g; rw [Set.IccExtend_range]; exact sub
  obtain ⟨t,ht⟩ := gs (mem_range_self (f := g) 0)
  obtain ⟨L,_,eq⟩ := hf.lift (continuous_IccExtend_iff.mpr ca) gs 0 t ht
  let A (x : I) := L x.val
  have lc : Continuous A := L.continuous.comp continuous_subtypeVal
  have lift (z : I) : f (A z) = α z := (eq _).trans (ge z)
  have li : Injective A := by
    intro x y h
    exact ia ((lift x).symm.trans ((congrArg f h).trans (lift y)))
  obtain ⟨i,j,lt,ends,bd⟩ : ∃ i j : I, A i < A j ∧ ({α i,α j} : Set Y) = {α 0,α 1} ∧
      ∀ z, A z ∈ Icc (A i) (A j) := by
    rcases lc.strictMono_of_inj_boundedOrder' li with m|m
    · exact ⟨0,1,m zero_lt_one,rfl,fun z => ⟨m.monotone bot_le,m.monotone le_top⟩⟩
    · exact ⟨1,0,m zero_lt_one,Set.pair_comm _ _,fun z => ⟨m.antitone le_top,m.antitone bot_le⟩⟩
  have onto (s : ℝ) (hs : s ∈ Icc (A i) (A j)) : ∃ z, A z = s := by
    obtain ⟨z,_,zs⟩ := isPreconnected_univ.intermediate_value (mem_univ i) (mem_univ j)
      lc.continuousOn hs
    exact ⟨z,zs⟩
  have ba : A j < A i + 1 := by
    by_contra! le
    obtain ⟨z,hz⟩ := onto (A i + 1) ⟨by linarith,le⟩
    have zi : z = i := ia (by rw [← lift z,← lift i,hz,hf.period (A i)])
    rw [zi] at hz
    linarith
  have cl : f '' Icc (A i) (A j) = range α := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨z,rfl⟩ := onto _ hs
      exact ⟨_,(lift z).symm⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,bd z,lift z⟩
  have ep : {f (A i),f (A j)} = ({α 0,α 1} : Set Y) := by rw [lift,lift,ends]
  refine ⟨_,_,lt,ba,cl,ep,?_,by rw [hf.interval_complement lt ba,cl]⟩
  have inj : InjOn f (Icc (A i) (A j)) :=
    fun _ h _ k => window_inj hf (A i) ⟨h.1,h.2.trans_lt ba⟩ ⟨k.1,k.2.trans_lt ba⟩
  have inc : ({A i,A j} : Set ℝ) ⊆ Icc (A i) (A j) := by
    rintro _ (rfl|rfl) <;> exact bd _
  have ds : Ioo (A i) (A j) = Icc (A i) (A j) \ {A i,A j} := by
    ext s
    simp only [mem_Ioo,mem_sdiff,mem_Icc,mem_insert_iff,mem_singleton_iff]
    grind
  rw [ds,image_sdiff_of_injOn inj inc,image_pair,cl,ep]

/-- Cutting out a closed embedded arc leaves a connected open arc whose closure
restores exactly the two endpoints. -/
theorem jordan_arc_complement (hc : Nonempty (C ≃ₜ Circle)) (ca : Continuous α)
    (ia : Injective α) (sub : range α ⊆ C) :
    IsPreconnected (C \ range α) ∧
      closure (C \ range α) = C \ (range α \ {α 0,α 1}) := by
  let e := hc.some.symm
  have hf := walk_simple e
  have rr := walk_range e
  obtain ⟨a,b,_,ba,_,ep,_,left⟩ := hf.arc_parameters ca ia (sub.trans rr.symm.subset)
  rw [rr] at left
  constructor
  · rw [← left]
    exact isPreconnected_Ioo.image _ hf.cont.continuousOn
  have cls : closure (walk e '' Ioo b (a+1)) = walk e '' Icc b (a+1) := by
    refine Set.Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image hf.cont).isClosed) ?_
    rw [← closure_Ioo ba.ne]
    exact image_closure_subset_closure_image hf.cont
  have split : Icc b (a+1) = Ioo b (a+1) ∪ {a+1,b} := by
    ext t
    simp only [mem_Icc,mem_union,mem_Ioo,mem_insert_iff,mem_singleton_iff]
    grind
  have sm : ({α 0,α 1} : Set Y) ⊆ C := by
    rintro _ (rfl|rfl) <;> exact sub (mem_range_self _)
  rw [← left,cls,split,image_union,image_pair,hf.period a,ep,left,sdiff_sdiff_right,
    inter_eq_self_of_subset_right sm]

end Surface.Curves
end
