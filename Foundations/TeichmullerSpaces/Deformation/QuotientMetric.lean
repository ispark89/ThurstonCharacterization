/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.LocalDuality

@[expose] public section
/-! # Transfer of the quotient norm to a nonlinear coordinate

The estimate on the image of a closed ball in the inverse function theorem
allows a nonlinear right inverse. A bounded linear splitting of a quotient
need not have norm close to one.
-/
open Set Filter Function Topology Metric
open scoped NNReal
noncomputable section
namespace Teichmuller.Deformation
variable {B E : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [MetricSpace X]
    {p : B → X} {c : X → E} {L : B →L[ℂ] E}

/-- Uniform comparison of the quotient metric with its infinitesimal norm.
The two lifting assumptions apply respectively to the derivative and to the
original metric projection. -/
theorem metricChart_of_quotient (d : HasStrictFDerivAt (c ∘ p) L 0)
    (bound : ∀ u, ‖L u‖ ≤ ‖u‖)
    (lift : ∀ b : ℝ, 1 < b → ∀ w, ∃ u, L u = w ∧ ‖u‖ ≤ b * ‖w‖)
    (inj : ∃ U ∈ 𝓝 (p 0), Set.InjOn c U)
    (upper : ∀ b : ℝ, 1 < b → ∀ᶠ q : B × B in 𝓝 (0,0),
      dist (p q.1) (p q.2) ≤ b * dist q.1 q.2)
    (lower : ∀ b : ℝ, 1 < b → ∀ V ∈ 𝓝 (0:B), ∀ᶠ q : X × X in 𝓝 (p 0,p 0),
      ∃ u ∈ V, ∃ v ∈ V, p u = q.1 ∧ p v = q.2 ∧ dist u v ≤ b * dist q.1 q.2) :
    MetricChart c (p 0) := by
  intro a ha
  have near : ∀ᶠ b : ℝ in 𝓝 1, b * b < a :=
    (continuousAt_id.mul continuousAt_id).eventually (gt_mem_nhds (by simpa using ha))
  obtain ⟨b,hb,bb⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b from self_mem_nhdsWithin).and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  have bp := zero_lt_one.trans hb
  obtain ⟨m,hm,mb⟩ := exists_between hb
  have mp := zero_lt_one.trans hm
  choose R right bd using lift m hm
  let I : L.NonlinearRightInverse := ⟨R,⟨m,mp.le⟩,bd,right⟩
  have cp : 0 < m⁻¹ - b⁻¹ := sub_pos.mpr (by simpa only [one_div] using one_div_lt_one_div_of_lt mp mb)
  let k : ℝ≥0 := ⟨m⁻¹ - b⁻¹,cp.le⟩
  obtain ⟨S,hs,approx⟩ := d.approximates_deriv_on_nhds (c := k) (Or.inr cp)
  obtain ⟨U,hu,j⟩ := inj
  have lip := upper b hb
  rw [nhds_prod_eq, Filter.Eventually,mem_prod_same_iff] at lip
  obtain ⟨D,hd,up⟩ := lip
  have pre : p ⁻¹' U ∈ 𝓝 (0:B) := by
    obtain ⟨ε,ep,s⟩ := Metric.mem_nhds_iff.mp hu
    filter_upwards [hd,ball_mem_nhds (0:B) (div_pos ep bp)] with v hv h
    have t : dist (p v) (p 0) ≤ b * dist v 0 := up (mk_mem_prod hv (mem_of_mem_nhds hd))
    exact s (t.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ bp).mp h))
  obtain ⟨r,rp,sr⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (inter_mem hd pre))
  let F := c ∘ p
  have sm : ∀ᶠ z : B × B in 𝓝 (0,0), dist z.1 0 + b * dist (F z.2) (F z.1) < r := by
    have c1 : ContinuousAt (fun z : B × B => F z.1) (0,0) := ContinuousAt.comp (f := Prod.fst) (g := F) d.continuousAt continuousAt_fst
    have c2 : ContinuousAt (fun z : B × B => F z.2) (0,0) := ContinuousAt.comp (f := Prod.snd) (g := F) d.continuousAt continuousAt_snd
    have t : ContinuousAt (fun z : B × B => dist z.1 0 + b * dist (F z.2) (F z.1)) (0,0) :=
      (continuousAt_fst.dist continuousAt_const).add (continuousAt_const.mul
        (c2.dist c1))
    exact t.eventually (gt_mem_nhds (by simpa using rp))
  rw [nhds_prod_eq, Filter.Eventually,mem_prod_same_iff] at sm
  obtain ⟨T,ht,t⟩ := sm
  have op : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun x => by simpa using bound x)
  obtain ⟨W,hw,wl⟩ := d.exists_lipschitzOnWith_of_nnNorm_lt ⟨b,bp.le⟩ (op.trans_lt hb)
  have h := lower b hb (W ∩ T ∩ D ∩ (p ⁻¹' U)) (inter_mem (inter_mem (inter_mem hw ht) hd) pre)
  rw [nhds_prod_eq, Filter.Eventually,mem_prod_same_iff] at h
  obtain ⟨V,hv,low⟩ := h
  refine ⟨V,hv,?_⟩
  intro y hy z hz
  obtain ⟨u,⟨⟨⟨uw,ut⟩,ud⟩,_⟩,v,⟨⟨⟨vw,vt⟩,_⟩,vu⟩,rfl,rfl,hDist⟩ :=
    low (mk_mem_prod hy hz)
  constructor
  · let ε := b * dist (F v) (F u)
    have nn : 0 ≤ ε := mul_nonneg bp.le dist_nonneg
    have rt : dist u 0 + ε < r := t (mk_mem_prod ut vt)
    have sub : closedBall u ε ⊆ S ∩ (D ∩ p ⁻¹' U) := by
      intro w hw'
      apply sr
      apply (dist_triangle w u 0).trans_lt
      rw [add_comm]
      exact lt_of_le_of_lt (add_le_add le_rfl (mem_closedBall.mp hw')) rt
    have reach : F v ∈ closedBall (F u) (((I.nnNorm : ℝ)⁻¹ - k) * ε) := by
      change dist (F v) (F u) ≤ (m⁻¹ - (m⁻¹ - b⁻¹)) * (b * dist (F v) (F u))
      rw [sub_sub_cancel,inv_mul_cancel_left₀ bp.ne']
    obtain ⟨w,hw',ew⟩ := approx.surjOn_closedBall_of_nonlinearRightInverse I nn
      (sub.trans inter_subset_left) reach
    have e : p w = p v := j (sub hw').2.2 vu ew
    have h1 : dist (p u) (p w) ≤ b * dist u w := up (mk_mem_prod ud (sub hw').2.1)
    have h2 : dist u w ≤ b * dist (F u) (F v) := by
      rw [dist_comm u w,dist_comm (F u)]
      exact mem_closedBall.mp hw'
    rw [e] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 bp.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right bb.le dist_nonneg))
  · have h1 : dist (F u) (F v) ≤ b * dist u v := wl.dist_le_mul _ uw _ vw
    exact h1.trans ((mul_le_mul_of_nonneg_left hDist bp.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right bb.le dist_nonneg))
end Teichmuller.Deformation
end
