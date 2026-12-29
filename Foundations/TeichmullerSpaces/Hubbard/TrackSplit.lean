/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.TrackDisk
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Order.T5

@[expose] public section
open Set Topology Filter
noncomputable section
namespace Teichmuller.Hubbard

variable {R : ℝ} {m : Bool}

private theorem straighten {a b : ↥(TrackDisk R m)} (p : Path a b)
    {D : Set ℂ} (cv : Convex ℝ D) (sub : D ⊆ TrackDisk R m) (range : ∀ t, (p t).val ∈ D) :
    ∃ q : Path a b, p.Homotopic q ∧
      ∀ s t : unitInterval, s ≤ t → dist (q t) (q s) ≤ dist a b * (t.val-s.val) := by
  have da : a.val ∈ D := by simpa using range 0
  have db : b.val ∈ D := by simpa using range 1
  let γ (t : unitInterval) := (1-t.val) • a.val + t.val • b.val
  have hd (t : unitInterval) : γ t ∈ D :=
    cv da db (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  let q : Path a b := {
    toFun := fun t => ⟨γ t, sub (hd t)⟩
    continuous_toFun := (show Continuous γ by unfold γ; fun_prop).subtype_mk _
    source' := Subtype.ext (by simp [γ])
    target' := Subtype.ext (by simp [γ]) }
  have qd (t : unitInterval) : (q t).val ∈ D := hd t
  let h : p.Homotopy q := {
    toFun := fun z => ⟨(1-z.1.val) • (p z.2).val + z.1.val • (q z.2).val,
      sub (cv (range z.2) (qd z.2) (sub_nonneg.mpr z.1.property.2) z.1.property.1
        (sub_add_cancel _ _))⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => Subtype.ext (by simp)
    map_one_left := fun _ => Subtype.ext (by simp)
    prop' := by
      intro t x hx
      apply Subtype.ext
      rcases hx with hx|hx
      · rw [hx]
        simp; ring
      rw [mem_singleton_iff] at hx
      rw [hx]
      simp; ring }
  refine ⟨q,⟨h⟩,?_⟩
  intro s t st
  change dist (γ t) (γ s) ≤ dist a.val b.val * _
  have e : γ t - γ s = (t.val-s.val) • (b.val - a.val) := by unfold γ; module
  rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from st)),
    ← dist_eq_norm,dist_comm b.val,mul_comm]

theorem split_paths (P : ∀ {a b : ↥(TrackDisk R m)}, Path a b → Prop)
    (join : ∀ {a b c} (p : Path a b) (q : Path b c) (r : Path a c),
      P p → P q → r.Homotopic (p.trans q) → P r)
    (line : ∀ {a b} (p q : Path a b), p.Homotopic q →
      (∀ s t : unitInterval, s ≤ t → dist (q t) (q s) ≤ dist a b * (t.val-s.val)) → P p)
    {a b} (p : Path a b) : P p := by
  have op : IsOpen (TrackDisk R m) := by
    cases m
    · simpa [TrackDisk] using (isOpen_lt (continuous_norm (E := ℂ)) (continuous_const (y := R)))
    · simpa [TrackDisk,Set.ofPred_and] using
        (isOpen_lt (continuous_norm (E := ℂ)) (continuous_const (y := R))).inter
          (isOpen_ne_fun continuous_id (continuous_const (y := (0:ℂ))))
  let T := fun s t => P (p.subpath s t)
  have tr : IsTrans unitInterval T :=
    ⟨fun s t u h k => join _ _ _ h k (Path.Homotopic.subpath_trans_subpath p s t u).symm⟩
  have near (s) : ∀ᶠ t in 𝓝 s, T s t ∧ T t s := by
    obtain ⟨δ,dp,d⟩ := Metric.isOpen_iff.mp op _ (p s).property
    have ct := continuous_subtypeVal.comp p.continuous
    have n := ct.continuousAt (x := s) (Metric.ball_mem_nhds _ dp)
    filter_upwards [ordConnectedComponent_mem_nhds.mpr n] with t ht
    have go (u v : unitInterval) (sub : uIcc u v ⊆ uIcc s t) : T u v := by
      have inD (x) : (p.subpath u v x).val ∈ Metric.ball (p s).val δ := by
        obtain ⟨w,hw,e⟩ := (p.range_subpath u v) ▸
          (show p.subpath u v x ∈ Set.range (p.subpath u v) from mem_range_self _)
        rw [← e]
        exact ht (sub hw)
      obtain ⟨q,h,k⟩ := straighten (p.subpath u v) (convex_ball _ _) d inD
      exact line _ q h k
    exact ⟨go s t Subset.rfl,go t s (by rw [uIcc_comm])⟩
  have h := PreconnectedSpace.induction₂' T near tr 0 1
  unfold T at h
  rw [Path.subpath_zero_one] at h
  have cast {u v i j} (r : Path u v) (l : i = u) (k : j = v) (g : P r) :
      P (r.cast l k) := by subst i; subst j; exact g
  exact cast _ p.source.symm p.target.symm h
end Teichmuller.Hubbard
