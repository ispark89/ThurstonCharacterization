/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinDirectedSide
public import Foundations.SurfaceTopology.Epstein.EpsteinDeckOrientation

public import Foundations.SurfaceTopology.Covering.FreeHomotopyReturn
@[expose] public section
open Surface.Covering
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {u j : ℝ → ℂ} {U : Set ℂ} {a b N : ℝ}

private theorem attach_line (h : IsPreconnected U) (c : Continuous u)
    (x : ℝ) (m : u x ∈ closure U) : IsPreconnected (U ∪ range u) := by
  have t : IsPreconnected (insert (u x) U) :=
    h.subset_closure (subset_insert _ _) (insert_subset m subset_closure)
  have r := t.union (u x) (mem_insert _ _) (mem_range_self _) (isConnected_range c).isPreconnected
  rwa [insert_union,insert_eq_of_mem (mem_union_right _ (mem_range_self x))] at r

/-- A proper line meeting a compact Jordan disk's boundary in one
interval misses its interior. -/
private theorem line_outside (h : IsClosedEmbedding u) (r : Region U)
    (k : IsCompact (closure U)) (e : frontier U ∩ range u = u '' Icc a b) :
    Disjoint U (range u) := by
  have pre (t) : u t ∈ frontier U ↔ t ∈ Icc a b := by
    constructor
    · intro ht
      obtain ⟨s,m,v⟩ := e.subset ⟨ht,mem_range_self _⟩
      exact h.injective v ▸ m
    · exact fun ht => (e.symm.subset (mem_image_of_mem _ ht)).1
  have out {J : Set ℝ} (c : IsPreconnected J) {t} (ht : t ∈ J) (m : u t ∈ U)
      (n : ∀ s ∈ J, s ∉ Icc a b) : J ⊆ u ⁻¹' closure U := by
    have sub : u '' J ⊆ U ∪ (closure U)ᶜ := by
      rw [r.split.cover]
      rintro _ ⟨s,l,rfl⟩
      exact mt (pre s).mp (n s l)
    exact image_subset_iff.mp (((c.image u h.continuous.continuousOn).subset_left_of_subset_union
      r.split.oa r.split.ob r.split.dis sub ⟨_,mem_image_of_mem u ht,m⟩).trans subset_closure)
  have lim := h.isCompact_preimage k
  apply disjoint_left.mpr
  rintro _ m ⟨t,rfl⟩
  by_cases lo : t < a
  · have v := out isPreconnected_Iio lo m (fun _ hs z => not_lt_of_ge z.1 hs)
    obtain ⟨l,hl⟩ := lim.bddBelow
    have l' := hl (v lo)
    exact not_le_of_gt (sub_one_lt l) (hl (v (show l-1 ∈ Iio a from by
      change l-1 < a; linarith)))
  have hi : b < t := lt_of_not_ge (fun le => r.split.off m ((pre t).mpr ⟨not_lt.mp lo,le⟩))
  have v := out isPreconnected_Ioi hi m (fun _ hs z => not_lt_of_ge z.2 hs)
  obtain ⟨l,hl⟩ := lim.bddAbove
  exact not_le_of_gt (lt_add_one l) (hl (v (show l+1 ∈ Ioi b from
    (hi.trans_le (hl (v hi))).trans (lt_add_one l))))

private theorem shift_sides (j1 : ∀ t ∈ Icc (0:ℝ) (1/4), j t = u (a + 4*N*t))
    (r : ℂ ≃ₜ ℂ)
    (j2 : ∀ t ∈ Icc (1/2:ℝ) (3/4), j t = r (u (b + 4*N*(t-1/2))))
    (n : 1 < N) :
    ∃ (k : ℤ) (s t : ℝ), ∀ (R : ℂ ≃ₜ ℂ), (∀ v : ℝ, R (u v) = r (u (v+k))) →
      ∀ᶠ v in 𝓝 s, R (j v) = j (v-s+t) := by
  let k := ⌊b-a⌋
  let y := a+k+N-b
  have g : 0 < y := by unfold y k; linarith [Int.lt_floor_add_one (b-a)]
  have le : y ≤ N := by unfold y k; linarith [Int.floor_le (b-a)]
  have p : 0 < 4*N := by linarith
  let x := y/2/(4*N)
  have xp : 0 < x := div_pos (by linarith) p
  have xq : x < 1/4 := (div_lt_iff₀ p).mpr (by linarith)
  let s := 1/4 - x
  let t := 1/2 + x
  refine ⟨k,s,t,fun R h => ?_⟩
  have ev : ∀ᶠ v in 𝓝 s, v-s+t ∈ Ioo (1/2:ℝ) (3/4) :=
    (show Continuous (fun v : ℝ => v-s+t) by fun_prop).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by simp [t,xp]) (by simp [t]; linarith))
  filter_upwards [ev,Ioo_mem_nhds (show 0 < s by unfold s; linarith)
    (show s < 1/4 by unfold s; linarith)] with v z w
  rw [j1 v (Ioo_subset_Icc_self w),j2 _ (Ioo_subset_Icc_self z),h]
  have e : x*(4*N) = y/2 := div_mul_cancel₀ _ p.ne'
  unfold s t
  unfold y at e
  congr 2
  linarith

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace Plane S] [OrientedSurface S] {p : ℂ → S}

/-- The two lifted boundary intervals of the disk are traversed in
the same parameter direction. A deck map identifying subintervals
therefore identifies their interior sides. -/
theorem rectangle_side (cov : IsCoveringMap p) (hu : IsClosedEmbedding u)
    (d r : ℂ ≃ₜ ℂ) (od : ∀ z, p (d z) = p z) (or' : ∀ z, p (r z) = p z)
    (step : ∀ t, d (u t) = u (t+1)) (back : ∀ t, d (r (u t)) = r (u (t-1)))
    (off : Disjoint (range u) (range (r ∘ u)))
    (hj : Simple j) (n : 1 < N)
    (j1 : ∀ t ∈ Icc (0:ℝ) (1/4), j t = u (a + 4*N*t))
    (j2 : ∀ t ∈ Icc (1/2:ℝ) (3/4), j t = r (u (b + 4*N*(t-1/2))))
    (e1 : range j ∩ range u = u '' Icc a (a+N))
    (e2 : range j ∩ range (r ∘ u) = (r ∘ u) '' Icc b (b+N)) :
    ∃ K : Set ℂ, IsPreconnected K ∧ Disjoint K (range u) ∧
      range (r ∘ u) ⊆ K ∧ range (r.symm ∘ u) ⊆ K := by
  let : ChartedSpace Plane ℂ := frame.toHomeomorph.symm.chartedSpace
  obtain ⟨A,h,c,e⟩ := compact_jordan hj.circle
  have one := line_outside hu h c (e ▸ e1 : frontier A ∩ range u = _)
  have two := line_outside (r.isClosedEmbedding.comp hu) h c
    (e ▸ e2 : frontier A ∩ range (r ∘ u) = _)
  have sub : range j ⊆ closure A := e ▸ frontier_subset_closure
  have left := attach_line h.con.isPreconnected hu.continuous a
    (sub (e1.symm.subset (mem_image_of_mem _ (left_mem_Icc.mpr (by linarith)))).1)
  have right := attach_line h.con.isPreconnected (r.continuous.comp hu.continuous) b
    (sub (e2.symm.subset (mem_image_of_mem _ (left_mem_Icc.mpr (by linarith)))).1)
  obtain ⟨k,s,t,shift⟩ := shift_sides j1 r j2 n
  let R := r.trans (d.symm ^ k)
  have step' (v : ℝ) : d.symm ((r ∘ u) v) = (r ∘ u) (v+1) :=
    d.symm_apply_eq.mpr (by simp [back])
  have m (v : ℝ) : R (u v) = r (u (v+k)) := deck_zpow_step _ step' k v
  have over (z) : p (R z) = p z := (deck_zpow_over d.symm
    (fun y => by simpa using (od (d.symm y)).symm) k (r z)).trans (or' z)
  have split : Split (range j) A (closure A)ᶜ := e ▸ h.split
  obtain ⟨z,x,y⟩ := positive_interior hj split R (deck_positive cov R over) (shift R m)
  refine ⟨(A ∪ range (r ∘ u)) ∪ R.symm '' (A ∪ range u),
    right.union z (Or.inl x) ⟨_,Or.inl y,R.symm_apply_apply z⟩
      (left.image _ R.symm.continuous.continuousOn),?_,subset_union_right.trans
        subset_union_left,?_⟩
  · apply disjoint_right.mpr
    rintro _ ⟨v,rfl⟩ (l|⟨w,jw,eq⟩)
    · exact l.elim (disjoint_right.mp one (mem_range_self _))
        (disjoint_left.mp off (mem_range_self _))
    · rw [R.symm_apply_eq.mp eq,m] at jw
      exact jw.elim (disjoint_right.mp two (mem_range_self (f := r ∘ u) _))
        (disjoint_right.mp off (mem_range_self (f := r ∘ u) _))
  · rintro _ ⟨v,rfl⟩
    right
    refine ⟨_,Or.inr ⟨v+↑(-k),?_⟩,R.symm_apply_apply _⟩
    change u _ = (d.symm ^ k) (r (r.symm (u v)))
    rw [r.apply_symm_apply,show d.symm = d⁻¹ from rfl,inv_zpow,← zpow_neg,deck_zpow_step d step]

end Surface.Epstein
end

