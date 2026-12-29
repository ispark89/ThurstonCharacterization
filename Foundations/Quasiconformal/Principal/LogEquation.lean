/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.LogRegularity
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

theorem potential_zero_at_infty {h : ℂ → ℂ} (hi : Integrable h) (R : ℝ)
    (hs : ∀ᵐ z : ℂ, z ∉ ball (0:ℂ) R → h z = 0) :
    Tendsto (cauchyPotential h) (cobounded ℂ) (𝓝 0) := by
  have t : Tendsto (fun d : ℝ => (1/Real.pi) * (d⁻¹ * ∫ z : ℂ, ‖h z‖)) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (∫ z : ℂ, ‖h z‖)).const_mul (1/Real.pi)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,dp,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (t.eventually (gt_mem_nhds he))).exists
  filter_upwards [eventually_cobounded_le_norm (R+d)] with z hz
  rw [dist_zero_right]
  exact (cauchyPotential_far_bound hi R hs dp z hz).trans_lt h

/-- Construct a classical solution of λ_bar - μ λ_z = σ, vanishing at infinity. -/
theorem solve_forced {μ σ : ℂ → ℂ} (dm : ContDiff ℝ 1 μ) (ds : ContDiff ℝ 1 σ)
    (cm : HasCompactSupport μ) (cs : HasCompactSupport σ)
    {k : ℝ} (bd : ∀ z, ‖μ z‖ ≤ k) (kl : k < 1) :
    ∃ u : ℂ → ℂ, ContDiff ℝ 1 u ∧ Tendsto u (cobounded ℂ) (𝓝 0) ∧
      ∀ z, dbar (fderiv ℝ u z) = μ z * dz (fderiv ℝ u z) + σ z := by
  have kn := (norm_nonneg _).trans (bd 0)
  obtain ⟨θ,hθ,inst,con⟩ := exists_beurlingLp_contraction k kl kn
  obtain ⟨R,hR⟩ := (cm.isCompact.union cs.isCompact).isBounded.subset_ball (0:ℂ)
  have sm (z) (hz : z ∉ ball (0:ℂ) R) : μ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun e => hz (hR (Or.inl e)))
  have ss (z) (hz : z ∉ ball (0:ℂ) R) : σ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun e => hz (hR (Or.inr e)))
  have m := dm.continuous.memLp_top_of_hasCompactSupport cm volume
  have s := ds.continuous.memLp_top_of_hasCompactSupport cs volume
  have nm : ‖m.toLp μ‖ ≤ k := by
    apply Lp.norm_le_of_ae_bound_top kn
    filter_upwards [m.coeFn_toLp] with z a
    rw [a]; exact bd z
  obtain ⟨f,hf,sf,ef⟩ := forced_density hθ R (m.toLp μ) (s.toLp σ)
    ((mul_le_mul_of_nonneg_right nm (norm_nonneg _)).trans_lt con)
    (by filter_upwards [m.coeFn_toLp] with z e h; exact e.trans (sm z h))
    (by filter_upwards [s.coeFn_toLp] with z e h; exact e.trans (ss z h))
  have eq : ∀ᵐ z : ℂ, f z = μ z * beurlingL2 f z + σ z := by
    filter_upwards [ef,m.coeFn_toLp,s.coeFn_toLp] with z e a b
    rwa [a,b] at e
  let u := cauchyPotential f
  have cu : ContDiff ℝ 1 u := potential_C1 hθ R μ σ dm ds cm cs ss bd con f hf sf eq
  have fi := memLp_one_iff_integrable.mp (memLp_of_diskSupport (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (Lp.memLp f) R sf)
  refine ⟨u,cu,potential_zero_at_infty fi R sf,?_⟩
  have h := (Admissible.smooth isOpen_univ cu).sobolev isOpen_univ
  have pq := interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩
  have q2 := interpQ_lt_two hθ
  have ex := weak_unique h.weakX (cauchyPotential_partial_x pq q2 f hf R sf) h.dx
    (localL2_memLp ((Lp.memLp _).add (Lp.memLp _)))
  have ey := weak_unique h.weakY (cauchyPotential_partial_y pq q2 f hf R sf) h.dy
    (localL2_const_mul (localL2_sub (localL2_memLp (Lp.memLp _)) (localL2_memLp (Lp.memLp _))) I)
  have ae : (fun z => dbar (fderiv ℝ u z)) =ᵐ[volume]
      (fun z => μ z * dz (fderiv ℝ u z) + σ z) := by
    filter_upwards [ex,ey,eq] with z a b e
    simp only [dbar,dz,a,b]
    ring_nf
    simp only [I_sq]
    linear_combination e
  have cd := (contDiff_one_iff_fderiv.mp cu).2
  have cμ := dm.continuous
  have cσ := ds.continuous
  have all := Measure.eq_of_ae_eq ae
    (by unfold dbar; fun_prop) (by unfold dz; fun_prop)
  exact congrFun all

theorem log_derivative {μ : ℂ → ℂ} (dm : ContDiff ℝ 2 μ) (cm : HasCompactSupport μ)
    {k : ℝ} (bd : ∀ z, ‖μ z‖ ≤ k) (kl : k < 1) :
    ∃ u : ℂ → ℂ, ContDiff ℝ 1 u ∧ Tendsto u (cobounded ℂ) (𝓝 0) ∧
      ∀ z, dbar (fderiv ℝ u z) = μ z * dz (fderiv ℝ u z) + dz (fderiv ℝ μ z) := by
  have h : ContDiff ℝ 1 (fderiv ℝ μ) := dm.fderiv_right (by norm_num)
  apply solve_forced (dm.of_le (by norm_num)) _ cm _ bd kl
  · unfold dz; fun_prop
  · exact (cm.fderiv ℝ).comp_left (g := dz) (by simp [dz])

end Quasiconformal.AhlforsBers
end
