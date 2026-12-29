/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPositionArc
public import Mathlib.Topology.Instances.AddCircle.Defs

/-! # A Jordan rectangle cut from two disjoint lifted lines -/
@[expose] public section
open Set Function Surface Thurston Topology Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
namespace Rectangle

variable {X : Type} [TopologicalSpace X] {x y z w : X}

private theorem periodic_arc (a : Path x x) (i : InjOn a (Iio 1)) :
    ∃ j : ℝ → X, Simple j ∧ range j = range a ∧ ∀ t ∈ Icc (0:ℝ) 1, j t = a.extend t := by
  let : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  let j := fun t : ℝ => AddCircle.liftIco 1 0 a.extend (t : AddCircle (1:ℝ))
  have eq := a.extend_zero.trans a.extend_one.symm
  have cj : Continuous j := (AddCircle.liftIco_zero_continuous eq a.continuous_extend.continuousOn).comp
    (AddCircle.continuous_mk' _)
  have p : Periodic j 1 := fun t => congrArg (AddCircle.liftIco 1 0 a.extend)
    (AddCircle.coe_add_period _ t)
  have same (t) (ht : t ∈ Icc (0:ℝ) 1) : j t = a.extend t := by
    rcases ht.2.eq_or_lt with g|g
    · rw [g,p.eq,← eq]
      exact AddCircle.liftIco_zero_coe_apply ⟨le_rfl,zero_lt_one⟩
    exact AddCircle.liftIco_zero_coe_apply ⟨ht.1,g⟩
  have rep (t : ℝ) : ∃ (r : I) (k : ℤ), r < 1 ∧ a r = j t ∧ t = r.val + k := by
    obtain ⟨k,h,_⟩ := existsUnique_sub_zsmul_mem_Ico (zero_lt_one : (0:ℝ) < 1) t 0
    rw [zero_add,zsmul_eq_mul,mul_one] at h
    let r : I := ⟨_,h.1,h.2.le⟩
    refine ⟨r,k,h.2,?_,by change t = t - k + k; ring⟩
    rw [← a.extend_apply r.property,← same _ r.property]
    simpa only [zsmul_eq_mul,mul_one] using (p.zsmul k).sub_eq t
  refine ⟨j,⟨cj,p,?_⟩,?_,same⟩
  · intro s t h
    obtain ⟨q,l,hq,eq,es⟩ := rep s
    obtain ⟨r,k,hr,er,et⟩ := rep t
    have g := i hq hr (eq.trans (h.trans er.symm))
    rw [g] at es
    exact ⟨l-k,by rw [Int.cast_sub]; linarith⟩
  · apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      obtain ⟨r,_,_,e,_⟩ := rep t
      exact ⟨r,e⟩
    rintro _ ⟨t,rfl⟩
    exact ⟨t.val,(same _ t.property).trans (a.extend_apply t.property)⟩

private theorem trans_injective {a : Path x y} {b : Path y x}
    (ia : Injective a) (ib : Injective b)
    (s : ∀ v ∈ range a, v ∈ range b → v = x ∨ v = y) :
    InjOn (a.trans b) (Iio 1) := by
  have no {t u : I} (l : 0 < u.val) (r : u.val < 1) (h : a t = b u) : False := by
    rcases s _ ⟨t,h⟩ (mem_range_self u) with e|e
    · exact r.ne (congrArg Subtype.val (ib (e.trans b.target.symm)))
    · exact l.ne' (congrArg Subtype.val (ib (e.trans b.source.symm)))
  intro t ht u hu h
  change t.val < 1 at ht
  change u.val < 1 at hu
  rw [Path.trans_apply,Path.trans_apply] at h
  split_ifs at h with p q q
  · have e : 2*t.val = 2*u.val := congrArg Subtype.val (ia h)
    exact Subtype.ext (by linarith)
  · exact (no (by dsimp; linarith) (by dsimp; linarith) h).elim
  · exact (no (by dsimp; linarith) (by dsimp; linarith) h.symm).elim
  · have e : 2*t.val-1 = 2*u.val-1 := congrArg Subtype.val (ib h)
    exact Subtype.ext (by linarith)

variable {u v : ℝ → ℂ}

theorem trim_bridge (hu : IsClosedEmbedding u) (hv : IsClosedEmbedding v)
    (off : Disjoint (range u) (range v)) {x y : ℂ}
    (hx : x ∈ range u) (hy : y ∈ range v) (a : Path x y) (i : Injective a) :
    ∃ (p q : ℝ) (γ : Path (u p) (v q)), Injective γ ∧ range γ ⊆ range a ∧
      ∀ x ∈ range γ, (x ∈ range u → x = u p) ∧ (x ∈ range v → x = v q) := by
  obtain ⟨s,ms,k⟩ := (hv.isClosed_range.preimage a.continuous).isCompact.exists_isLeast
    ⟨1,show a 1 ∈ range v by rwa [a.target]⟩
  obtain ⟨q,eq⟩ := show a s ∈ range v from ms
  obtain ⟨t,⟨le,mt⟩,h⟩ := (isClosed_Iic.inter (hu.isClosed_range.preimage a.continuous)).isCompact.exists_isGreatest
    (s := Iic s ∩ a ⁻¹' range u) ⟨0,s.property.1,show a 0 ∈ range u by rwa [a.source]⟩
  obtain ⟨p,ep⟩ := show a t ∈ range u from mt
  have ne : t ≠ s := fun e => disjoint_left.mp off mt (e.symm ▸ ms)
  let γ : Path (u p) (v q) := (a.subpath t s).cast ep eq
  have rg : range γ = a '' Icc t s := a.range_subpath_of_le _ _ le
  refine ⟨p,q,γ,Position.inj_subpath i ne,rg.subset.trans (image_subset_range _ _),?_⟩
  rw [rg]
  rintro _ ⟨w,⟨l,r⟩,rfl⟩
  exact ⟨fun m => (congrArg a (le_antisymm (h ⟨r,m⟩) l)).trans ep.symm,
    fun m => (congrArg a (le_antisymm r (k m))).trans eq.symm⟩

private theorem leg (hu : IsClosedEmbedding u) (a : ℝ) {N : ℝ} (pos : 0 < N) :
    ∃ p : Path (u a) (u (a+N)), Injective p ∧ range p = u '' Icc a (a+N) ∧
      ∀ t ∈ Icc (0:ℝ) 1, p.extend t = u (a + N*t) := by
  let p : Path (u a) (u (a+N)) :=
    ⟨⟨fun t => u (a+N*t.val),hu.continuous.comp (by fun_prop)⟩,by simp,by simp⟩
  refine ⟨p,?_,?_,fun t ht => p.extend_apply ht⟩
  · intro s t h
    exact Subtype.ext (mul_left_cancel₀ pos.ne' (add_left_cancel
      (show a + N*s.val = a + N*t.val from hu.injective h)))
  · apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      exact ⟨a+N*t.val,⟨by nlinarith [t.property.1],by nlinarith [t.property.2]⟩,rfl⟩
    rintro _ ⟨t,ht,rfl⟩
    have m : (t-a)/N ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht.1) pos.le,(div_le_iff₀ pos).mpr (by linarith [ht.2])⟩
    refine ⟨⟨_,m⟩,?_⟩
    change u (a+N*((t-a)/N)) = u t
    rw [mul_div_cancel₀ _ pos.ne']
    congr 1
    ring

theorem spanned (hu : IsClosedEmbedding u) (hv : IsClosedEmbedding v)
    (off : Disjoint (range u) (range v))
    {a b N : ℝ} (pos : 0 < N) {γ : Path (u a) (v (b+N))} {δ : Path (u (a+N)) (v b)}
    (iγ : Injective γ) (iδ : Injective δ)
    (hγ : ∀ x ∈ range γ, (x ∈ range u → x = u a) ∧ (x ∈ range v → x = v (b+N)))
    (hδ : ∀ x ∈ range δ, (x ∈ range u → x = u (a+N)) ∧ (x ∈ range v → x = v b))
    (d : Disjoint (range γ) (range δ)) :
    ∃ j : ℝ → ℂ, Simple j ∧
      range j = (u '' Icc a (a+N) ∪ range δ) ∪ (v '' Icc b (b+N) ∪ range γ) ∧
      (∀ t ∈ Icc (0:ℝ) (1/4), j t = u (a + 4*N*t)) ∧
      ∀ t ∈ Icc (1/2:ℝ) (3/4), j t = v (b + 4*N*(t-1/2)) := by
  obtain ⟨p,ip,rp,ep⟩ := leg hu a pos
  obtain ⟨q,iq,rq,eq⟩ := leg hv b pos
  have su : range p ⊆ range u := rp.subset.trans (image_subset_range _ _)
  have sv : range q ⊆ range v := rq.subset.trans (image_subset_range _ _)
  have ij : Injective γ.symm := fun _ _ e => unitInterval.symm_involutive.injective (iγ e)
  have one : Injective (p.trans δ) := Position.splice_injective ip iδ (by
    intro t s k
    exact iδ (((hδ _ (mem_range_self s)).1 (su ⟨t,k⟩)).trans δ.source.symm))
  have two : Injective (q.trans γ.symm) := Position.splice_injective iq ij (by
    intro t s k
    have m : γ.symm s ∈ range γ := (Path.symm_range γ).subset (mem_range_self s)
    exact ij (((hγ _ m).2 (sv ⟨t,k⟩)).trans γ.symm.source.symm))
  have same : ∀ z ∈ range (p.trans δ), z ∈ range (q.trans γ.symm) → z = u a ∨ z = v b := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    rintro z (l|l) (r|r)
    · exact (disjoint_left.mp off (su l) (sv r)).elim
    · exact Or.inl ((hγ z r).1 (su l))
    · exact Or.inr ((hδ z l).2 (sv r))
    · exact (disjoint_left.mp d r l).elim
  obtain ⟨j,hj,rj,ej⟩ := periodic_arc _ (trans_injective one two same)
  refine ⟨j,hj,?_,?_,?_⟩
  · rwa [Path.trans_range,Path.trans_range,Path.trans_range,Path.symm_range,rp,rq] at rj
  · rintro t ⟨l,r⟩
    rw [ej t ⟨l,by linarith⟩,Path.extend_trans_of_le_half _ _ (by linarith),
      Path.extend_trans_of_le_half _ _ (by linarith),ep _ (by constructor <;> linarith)]
    congr 1
    ring
  · rintro t ⟨l,r⟩
    rw [ej t (by constructor <;> linarith),Path.extend_trans_of_half_le _ _ l,
      Path.extend_trans_of_le_half _ _ (by linarith),eq _ (by constructor <;> linarith)]
    congr 1
    ring

/-- Move the ends and interior of a bridge by a homeomorphism translating both lines. -/
theorem moved {a b p q : ℝ} (c : Path (u p) (v q)) (i : Injective c)
    (h : ∀ x ∈ range c, (x ∈ range u → x = u p) ∧ (x ∈ range v → x = v q))
    (e : ℂ → ℂ) (ie : Injective e) (ce : Continuous e) (n : ℝ)
    (fw : ∀ t, e (u t) = u (t+n)) (bw : ∀ t, e (v t) = v (t-n))
    (ea : p+n = a) (eb : q-n = b) :
    ∃ δ : Path (u a) (v b), Injective δ ∧ range δ = e '' range c ∧
      ∀ x ∈ range δ, (x ∈ range u → x = u a) ∧ (x ∈ range v → x = v b) := by
  subst a b
  let δ : Path (u (p+n)) (v (q-n)) := ⟨⟨e ∘ c,ce.comp c.continuous⟩,
    (congrArg e c.source).trans (fw p),(congrArg e c.target).trans (bw q)⟩
  refine ⟨δ,ie.comp i,range_comp e c,?_⟩
  rintro _ ⟨t,rfl⟩
  constructor
  · rintro ⟨s,l⟩
    have w : c t ∈ range u := ⟨s-n,ie (by rw [fw,sub_add_cancel]; exact l)⟩
    change e (c t) = _
    rw [(h _ (mem_range_self t)).1 w,fw]
  · rintro ⟨s,l⟩
    have w : c t ∈ range v := ⟨s+n,ie (by rw [bw,add_sub_cancel_right]; exact l)⟩
    change e (c t) = _
    rw [(h _ (mem_range_self t)).2 w,bw]

theorem iter_add (d : ℂ ≃ₜ ℂ) (step : ∀ t, d (u t) = u (t+1)) (m : ℕ) (t : ℝ) :
    d^[m] (u t) = u (t+m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply',ih,step,Nat.cast_succ,add_assoc]

theorem iter_sub (d : ℂ ≃ₜ ℂ) (back : ∀ t, d (v t) = v (t-1)) (m : ℕ) (t : ℝ) :
    d^[m] (v t) = v (t-m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply',ih,back,Nat.cast_succ,sub_sub]

end Rectangle

/-- An embedded bridge and a distant deck translate bound a Jordan rectangle.
The two lifted segments occur with increasing parameter on the oriented boundary. -/
theorem exists_rectangle {u : ℝ → ℂ} (hu : IsClosedEmbedding u) (d r : ℂ ≃ₜ ℂ)
    (step : ∀ t, d (u t) = u (t+1)) (back : ∀ t, d (r (u t)) = r (u (t-1)))
    (off : Disjoint (range u) (range (r ∘ u)))
    (esc : ∀ K : Set ℂ, IsCompact K → ∃ n : ℕ, 0 < n ∧ Disjoint K ((d^[n]) '' K)) :
    ∃ (j : ℝ → ℂ) (a b N : ℝ) (B : Set ℂ), Simple j ∧ 1 < N ∧
    (∀ t ∈ Icc (0:ℝ) (1/4), j t = u (a + 4*N*t)) ∧
    (∀ t ∈ Icc (1/2:ℝ) (3/4), j t = r (u (b + 4*N*(t-1/2)))) ∧
    (range j ∩ range u = u '' Icc a (a+N)) ∧
    (range j ∩ range (r ∘ u) = (r ∘ u) '' Icc b (b+N)) ∧
    IsConnected B ∧ B ⊆ range j ∧ Disjoint B (range u ∪ range (r ∘ u)) ∧
    u a ∈ closure B ∧ r (u (b+N)) ∈ closure B := by
  let v := r ∘ u
  have hv : IsClosedEmbedding v := r.isClosedEmbedding.comp hu
  have neq : u 0 ≠ v 0 := fun e => disjoint_left.mp off (mem_range_self (0:ℝ)) ⟨0,e.symm⟩
  obtain ⟨a,q,c,i,_,h⟩ := Rectangle.trim_bridge hu hv off (mem_range_self (0:ℝ))
    (mem_range_self (0:ℝ)) (Path.segment (u 0) (v 0)) (Path.segment_injective_of_ne neq)
  have k := isCompact_range c.continuous
  obtain ⟨n,hn,sep⟩ := esc _ (k.union (k.image d.continuous))
  have nn : 1 < n := by
    by_contra! e
    have eq : n = 1 := by omega
    subst n
    exact disjoint_left.mp sep (Or.inr ⟨c 0,mem_range_self 0,rfl⟩)
      ⟨c 0,Or.inl (mem_range_self _),rfl⟩
  have pos : 1 < (n:ℝ) := by exact_mod_cast nn
  let b := q - (n:ℝ)
  have bb : b + n = q := sub_add_cancel _ _
  let γ : Path (u a) (v (b+n)) := c.cast rfl (congrArg v bb)
  have iγ : Injective γ := i
  have hγ : ∀ x ∈ range γ, (x ∈ range u → x = u a) ∧ (x ∈ range v → x = v (b+n)) := by
    intro x hx
    exact ⟨(h x hx).1,fun h' => ((h x hx).2 h').trans (congrArg v bb.symm)⟩
  obtain ⟨δ,iδ,rδ,hδ⟩ := Rectangle.moved (a := a+n) (b := b) c i h (d^[n])
    (d.injective.iterate n) (d.continuous.iterate n) n
    (Rectangle.iter_add d step n) (Rectangle.iter_sub d (v := v) back n) rfl rfl
  have dis : Disjoint (range γ) (range δ) := by
    rw [rδ]
    exact sep.mono subset_union_left (image_mono subset_union_left)
  obtain ⟨j,hj,rj,first,second⟩ := Rectangle.spanned hu hv off (zero_lt_one.trans pos)
    iγ iδ hγ hδ dis

  have la : a ≤ a+n := by linarith
  have lb : b ≤ b+n := by linarith
  have conn := (isConnected_Ioo (zero_lt_one : (0:I)<1)).image γ γ.continuous.continuousOn
  have cl : γ '' Icc (0:I) 1 ⊆ closure (γ '' Ioo (0:I) 1) := by
    rw [← closure_Ioo zero_ne_one]
    exact image_closure_subset_closure_image γ.continuous
  refine ⟨j,a,b,n,_,hj,pos,first,second,?_,?_,conn,?_,?_,?_,?_⟩
  · rw [rj]
    refine Subset.antisymm ?_ (fun _ k => ⟨Or.inl (Or.inl k),image_subset_range _ _ k⟩)
    rintro x ⟨((l|l)|(l|l)),k⟩
    · exact l
    · exact ⟨_,right_mem_Icc.mpr la,((hδ _ l).1 k).symm⟩
    · exact (disjoint_left.mp off k (image_subset_range _ _ l)).elim
    · exact ⟨_,left_mem_Icc.mpr la,((hγ _ l).1 k).symm⟩
  · rw [rj]
    refine Subset.antisymm ?_ (fun _ k => ⟨Or.inr (Or.inl k),image_subset_range _ _ k⟩)
    rintro x ⟨((l|l)|(l|l)),k⟩
    · exact (disjoint_left.mp off (image_subset_range _ _ l) k).elim
    · exact ⟨_,left_mem_Icc.mpr lb,((hδ _ l).2 k).symm⟩
    · exact l
    · exact ⟨_,right_mem_Icc.mpr lb,((hγ _ l).2 k).symm⟩
  · exact fun _ k => rj.symm.subset (Or.inr (Or.inr (image_subset_range _ _ k)))
  · rw [disjoint_left]
    rintro _ ⟨t,ht,rfl⟩ (m|m)
    · exact ht.1.ne' (iγ (((hγ _ (mem_range_self t)).1 m).trans γ.source.symm))
    · exact ht.2.ne (iγ (((hγ _ (mem_range_self t)).2 m).trans γ.target.symm))
  · exact cl ⟨0,left_mem_Icc.mpr zero_le_one,γ.source⟩
  · exact cl ⟨1,right_mem_Icc.mpr zero_le_one,γ.target⟩

end Surface.Epstein
end

