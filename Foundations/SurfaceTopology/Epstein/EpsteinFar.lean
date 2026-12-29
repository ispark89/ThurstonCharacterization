/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRectangle
public import Foundations.SurfaceTopology.Epstein.EpsteinDeckOrientation

/-! # Jordan rectangles with the two bridges outside a prescribed compact set -/
@[expose] public section
open Set Function Surface Thurston Topology Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
namespace Rectangle

/-- Any two distinct points in an open connected planar set are joined by an arc. -/
theorem arc_in {O : Set ℂ} (op : IsOpen O) (co : IsConnected O)
    {x y : ℂ} (hx : x ∈ O) (hy : y ∈ O) (ne : x ≠ y) :
    ∃ c : Path x y, Injective c ∧ range c ⊆ O := by
  let P := fun l r : ℂ => l = r ∨ ∃ c : Path l r, Injective c ∧ range c ⊆ O
  suffices h : P x y from h.resolve_left ne
  refine co.isPreconnected.induction₂ P ?_ ?_ ?_ hx hy
  · intro a ha
    obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp op a ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a pos)] with b hb
    by_cases e : a = b
    · exact Or.inl e
    refine Or.inr ⟨Path.segment a b,Path.segment_injective_of_ne e,?_⟩
    rw [Path.range_segment]
    exact ((convex_ball a r).segment_subset (mem_ball_self pos) hb).trans sub
  · rintro a b c _ _ _ (rfl|⟨p,i,s⟩) q
    · exact q
    rcases q with rfl|⟨q,j,t⟩
    · exact Or.inr ⟨p,i,s⟩
    by_cases off : a ∈ range q
    · obtain ⟨z,hz⟩ := off
      by_cases e : z = 1
      · exact Or.inl (hz.symm.trans ((congrArg q e).trans q.target))
      refine Or.inr ⟨(q.subpath z 1).cast hz.symm q.target.symm,Position.inj_subpath j e,?_⟩
      exact (q.range_subpath_of_le _ _ le_top).subset.trans ((image_subset_range _ _).trans t)
    obtain ⟨w,l,m,_⟩ := Position.chase (D := ∅) i j
      (Position.miss (by simp)) (Position.miss (by simp)) (by simp) (by simp) (by simp) off
    exact Or.inr ⟨w,l,m.trans (union_subset s t)⟩
  · rintro a b _ _ (rfl|⟨p,i,s⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨p.symm,fun _ _ h => unitInterval.symm_involutive.injective (i h),
      (Path.symm_range p).subset.trans s⟩

private theorem side {u v : ℝ → ℂ} {F : ℂ → ℝ} (cf : Continuous F)
    (zero : ∀ z, z ∈ range u ↔ F z = 0) (vp : ∀ z ∈ range v, 0 < F z)
    {a b : ℝ} {c : Path (u a) (v b)} (i : Injective c)
    (h : ∀ x ∈ range c, (x ∈ range u → x = u a) ∧ (x ∈ range v → x = v b)) :
    ∀ z ∈ range c, 0 ≤ F z := by
  rintro _ ⟨t,rfl⟩
  by_contra! neg
  have pos : 0 < F (c 1) := vp _ ⟨b,c.target.symm⟩
  obtain ⟨s,m,e⟩ := intermediate_value_Icc (show t ≤ 1 from le_top)
    (cf.comp c.continuous).continuousOn (show (0:ℝ) ∈ Icc (F (c t)) (F (c 1)) from ⟨neg.le,pos.le⟩)
  have l : c s = u a := (h _ (mem_range_self s)).1 ((zero _).mpr e)
  have g : s = 0 := i (l.trans c.source.symm)
  have k : t = s := le_antisymm m.1 (g ▸ (bot_le : (0:I) ≤ t))
  exact neg.ne (by rw [k]; exact e)

end Rectangle

/-- Join the lifted lines by two translates of the same arc, avoiding a third line.
The bridges can be chosen to miss any given compact set. -/
theorem far_rectangle {S : Type} [TopologicalSpace S] [T2Space S] {p : ℂ → S}
    (cov : IsCoveringMap p) {u v w : ℝ → ℂ} (hu : IsClosedEmbedding u)
    (hv : IsClosedEmbedding v) (_hw : IsClosedEmbedding w) (uv : Disjoint (range u) (range v))
    (d : ℂ ≃ₜ ℂ) (od : ∀ z, p (d z) = p z) (step : ∀ t, d (u t) = u (t+1))
    (back : ∀ t, d (v t) = v (t-1)) (fw : ∀ t, d (w t) = w (t+1))
    {F : ℂ → ℝ} (cf : Continuous F) (zero : ∀ z, z ∈ range u ↔ F z = 0)
    (vp : ∀ z ∈ range v, 0 < F z)
    (same : ∃ O : Set ℂ, IsOpen O ∧ IsConnected O ∧ Disjoint O (range w) ∧
      range u ⊆ O ∧ range v ⊆ O)
    (K : Set ℂ) (kc : IsCompact K) (t : ℝ) :
    ∃ j : ℝ → ℂ, Simple j ∧ u t ∈ range j ∧ Disjoint (range j) (range w) ∧
      range j ∩ K ⊆ range u ∪ range v ∧ (∀ z ∈ range j, 0 ≤ F z) := by
  obtain ⟨O,op,co,ow,ou,ov⟩ := same
  have ne : u 0 ≠ v 0 := fun e => disjoint_left.mp uv (mem_range_self (0:ℝ)) ⟨0,e.symm⟩
  obtain ⟨z,iz,sz⟩ := Rectangle.arc_in op co (ou (mem_range_self (0:ℝ)))
    (ov (mem_range_self (0:ℝ))) ne
  obtain ⟨l,r,c,i,sc,h⟩ := Rectangle.trim_bridge hu hv uv
    (mem_range_self (0:ℝ)) (mem_range_self (0:ℝ)) z iz
  have cw : Disjoint (range c) (range w) := ow.mono_left (sc.trans sz)
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (eventually_disjoint_translate cov d od u hu step _ (kc.union (isCompact_range c.continuous)))
  obtain ⟨k,hk⟩ := exists_nat_gt |l-t|
  let n := m + k
  have mn : m ≤ n := Nat.le_add_right _ _
  have kn : (k:ℝ) ≤ n := by exact_mod_cast Nat.le_add_left k m
  have pos : (0:ℝ) < n := (lt_of_le_of_lt (abs_nonneg _) hk).trans_le kn
  have inv : LeftInverse (d^[n]) (d.symm^[n]) := (show LeftInverse d d.symm from
    d.apply_symm_apply).iterate n
  let N := 2*(n:ℝ)
  let a := l - (n:ℝ)
  let b := r - (n:ℝ)
  have inside : t ∈ Icc a (a+N) := by
    obtain ⟨l₁,l₂⟩ := abs_lt.mp hk
    dsimp [a,N]
    constructor <;> linarith
  obtain ⟨γ,iγ,rγ,hγ⟩ := Rectangle.moved (a := a) (b := b+N) c i h (d.symm^[n])
    (d.symm.injective.iterate n) (d.symm.continuous.iterate n) (-(n:ℝ))
    (fun s => d.injective.iterate n (by rw [inv _,Rectangle.iter_add d step _ _,← sub_eq_add_neg,sub_add_cancel]))
    (fun s => d.injective.iterate n (by rw [inv _,Rectangle.iter_sub d back _ _,sub_neg_eq_add,
      add_sub_cancel_right]))
    (by simp [a,sub_eq_add_neg]) (by dsimp [b,N]; ring)
  obtain ⟨δ,iδ,rδ,hδ⟩ := Rectangle.moved (a := a+N) (b := b) c i h (d^[n])
    (d.injective.iterate n) (d.continuous.iterate n) n
    (Rectangle.iter_add d step n) (Rectangle.iter_sub d back n) (by dsimp [a,N]; ring) rfl

  have dis : Disjoint (range γ) (range δ) := by
    rw [rγ,rδ,disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    apply disjoint_left.mp (hm (n+n) (by omega)) (Or.inr hx)
    refine ⟨y,Or.inr hy,?_⟩
    rw [iterate_add_apply,e,inv _]
  have kg : Disjoint K (range γ) := by
    rw [rγ,disjoint_left]
    rintro _ k ⟨x,hx,rfl⟩
    exact disjoint_left.mp (hm n mn) (Or.inr hx) ⟨_,Or.inl k,inv _⟩
  have kd : Disjoint K (range δ) := by
    rw [rδ]
    exact (hm n mn).mono subset_union_left (image_mono subset_union_right)
  have gw : Disjoint (range γ) (range w) := by
    rw [rγ,disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨s,e⟩
    exact disjoint_left.mp cw hx ⟨s+n,by rw [← Rectangle.iter_add d fw _ _,e,inv _]⟩
  have dw : Disjoint (range δ) (range w) := by
    rw [rδ,disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨s,e⟩
    exact disjoint_left.mp cw hx ⟨s-n,d.injective.iterate n
      (by rw [Rectangle.iter_add d fw _ _,sub_add_cancel,e])⟩
  obtain ⟨j,hj,rj,_,_⟩ := Rectangle.spanned hu hv uv (by unfold N; positivity : 0 < N)
    iγ iδ hγ hδ dis
  refine ⟨j,hj,?_⟩
  rw [rj]
  refine ⟨Or.inl (Or.inl ⟨t,inside,rfl⟩),?_,?_,?_⟩
  · rw [disjoint_union_left,disjoint_union_left,disjoint_union_left]
    exact ⟨⟨ow.mono_left ((image_subset_range _ _).trans ou),dw⟩,
      ow.mono_left ((image_subset_range _ _).trans ov),gw⟩
  · rintro x ⟨((l|l)|(l|l)),k⟩
    · exact Or.inl (image_subset_range _ _ l)
    · exact (disjoint_left.mp kd k l).elim
    · exact Or.inr (image_subset_range _ _ l)
    · exact (disjoint_left.mp kg k l).elim
  · rintro x ((l|l)|(l|l))
    · exact ((zero _).mp (image_subset_range _ _ l)).ge
    · exact Rectangle.side cf zero vp iδ hδ _ l
    · exact (vp _ (image_subset_range _ _ l)).le
    · exact Rectangle.side cf zero vp iγ hγ _ l

end Surface.Epstein
end
