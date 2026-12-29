/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.PathUpper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
open Set Filter Topology MeasureTheory
noncomputable section
namespace Teichmuller.Hubbard

variable {W : Type} [MetricSpace W] {p : ℝ → W} {F u : ℝ → ℝ} {T : ℝ}

/-- Approach both endpoints from inside the open rectangle. -/
theorem closed_row_dist (ct : ContinuousOn p (Icc 0 T)) (cf : ContinuousOn F (Icc 0 T))
    {a b : ℝ} (apos : 0 ≤ a) (ab : a < b) (bt : b ≤ T)
    (est : ∀ r s : ℚ, a < (r:ℝ) → r < s → (s:ℝ) < b →
      dist (p r) (p s) ≤ F s - F r) :
    dist (p a) (p b) ≤ F b - F a := by
  let K := (Icc 0 T) ×ˢ (Icc 0 T)
  have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc apos bt
  have cp : ContinuousOn (fun w : ℝ × ℝ => F w.2 - F w.1 - dist (p w.1) (p w.2)) K := by
    have a1 : MapsTo Prod.fst K (Icc 0 T) := fun _ m => m.1
    have a2 : MapsTo Prod.snd K (Icc 0 T) := fun _ m => m.2
    exact ((cf.comp continuous_snd.continuousOn a2).sub (cf.comp continuous_fst.continuousOn a1)).sub
      (continuous_dist.comp_continuousOn ((ct.comp continuous_fst.continuousOn a1).prodMk (ct.comp continuous_snd.continuousOn a2)))
  by_contra! bad
  have m : (a,b) ∈ K := ⟨sub (left_mem_Icc.mpr ab.le),sub (right_mem_Icc.mpr ab.le)⟩
  obtain ⟨ε,ep,near⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((cp (a,b) m).eventually (gt_mem_nhds (sub_neg.mpr bad))))
  obtain ⟨r,ra,rb⟩ := exists_rat_btwn (lt_min ab (lt_add_of_pos_right a ep))
  obtain ⟨s,sr,sb⟩ := exists_rat_btwn (max_lt (lt_min_iff.mp rb).1 (sub_lt_self b ep))
  obtain ⟨rs,es⟩ := max_lt_iff.mp sr
  have d : dist ((r:ℝ),(s:ℝ)) (a,b) < ε := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt]
    constructor <;> constructor <;> linarith [(lt_min_iff.mp rb).2]
  have h := near (y := ((r:ℝ),(s:ℝ))) d
    ⟨sub ⟨ra.le,(lt_min_iff.mp rb).1.le⟩,sub ⟨(ra.trans rs).le,sb.le⟩⟩
  exact (sub_neg.mp h).not_ge (est r s ra (by exact_mod_cast rs) sb)

theorem row_dist_bound (tp : 0 < T) (ct : ContinuousOn p (Icc 0 T))
    (int : IntegrableOn u (Ioo 0 T))
    (loc : ∀ x ∈ Icc 0 T, ∃ ε > (0:ℝ), ∀ r s : ℚ, 0 < (r:ℝ) → r < s → (s:ℝ) < T →
      x-ε < (r:ℝ) → (s:ℝ) < x+ε → dist (p r) (p s) ≤ ∫ t in Ioo (r:ℝ) (s:ℝ), u t)
    {a b : ℝ} (apos : 0 ≤ a) (ab : a ≤ b) (bt : b ≤ T) :
    dist (p a) (p b) ≤ (∫ t in (0:ℝ)..b, u t) - ∫ t in (0:ℝ)..a, u t := by
  let F := fun v => ∫ t in (0:ℝ)..v, u t
  have it : IntervalIntegrable u volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le tp.le).mpr int
  have cf : ContinuousOn F (Icc 0 T) := by
    rw [← uIcc_of_le tp.le]
    exact intervalIntegral.continuousOn_primitive_interval (by rw [uIcc_of_le tp.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le tp.le).mp it)
  have iv {v : ℝ} (m : v ∈ Icc 0 T) : IntervalIntegrable u volume 0 v :=
    it.mono_set (by rw [uIcc_of_le tp.le,uIcc_of_le m.1]; exact Icc_subset_Icc le_rfl m.2)
  let S := {v | dist (p a) (p v) ≤ F v - F a}
  have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc apos bt
  have cl : IsClosed (S ∩ Icc a b) := by
    have h : ContinuousOn (fun v => F v - F a - dist (p a) (p v)) (Icc a b) :=
      (((cf.mono sub).sub continuousOn_const).sub (continuous_dist.comp_continuousOn (continuousOn_const.prodMk (ct.mono sub))))
    rw [inter_comm]
    simpa [S,preimage_ofPred_eq,Ici,sub_nonneg] using
      h.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0:ℝ)))
  apply cl.mem_of_ge_of_forall_exists_gt (by simp [S]) ab
  rintro x ⟨hx,xa,xb⟩
  change dist (p a) (p x) ≤ F x - F a at hx
  have xp := apos.trans xa
  obtain ⟨ε,ep,bnd⟩ := loc x ⟨xp,xb.le.trans bt⟩
  obtain ⟨y,xy,ym⟩ := exists_between (lt_min xb (lt_add_of_pos_right x ep))
  obtain ⟨yb,ye⟩ := lt_min_iff.mp ym
  have hxy : dist (p x) (p y) ≤ F y - F x := by
    apply closed_row_dist ct cf xp xy (yb.le.trans bt)
    intro r s xr rs sy
    have r0 := xp.trans_lt xr
    have st := (sy.trans yb).trans_le bt
    have l : (r:ℝ) < s := by exact_mod_cast rs
    unfold F
    rw [intervalIntegral.integral_interval_sub_left (iv ⟨(r0.trans l).le,st.le⟩)
      (iv ⟨r0.le,(l.trans st).le⟩),intervalIntegral.integral_of_le l.le,integral_Ioc_eq_integral_Ioo]
    exact bnd r s r0 rs st ((sub_lt_self _ ep).trans xr) (sy.trans ye)
  refine ⟨y,?_,xy,yb.le⟩
  change dist (p a) (p y) ≤ F y - F a
  linarith [dist_triangle (p a) (p x) (p y)]
end Teichmuller.Hubbard
