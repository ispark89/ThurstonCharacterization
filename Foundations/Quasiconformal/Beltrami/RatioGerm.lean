/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Tensor.QCTensor
public import Foundations.Quasiconformal.Beltrami.LpGerm

@[expose] public section
/-! # Holomorphic families of Beltrami quotients under small perturbations -/
open Set Filter Topology MeasureTheory Complex
noncomputable section
namespace Surface.Beltrami

private theorem variation {A B : ℂ →L[ℝ] ℂ} {k δ : ℝ}
    (hk : k < 1) (h : ‖dbar A‖ ≤ k * ‖dz A‖) (pos : 0 ≤ δ)
    (bd : ∀ a : ℂ, ‖B a - A a‖ ≤ δ * ‖A a‖) :
    ‖dz B - dz A‖ ≤ 2 * δ * ‖dz A‖ ∧ ‖dbar B - dbar A‖ ≤ 2 * δ * ‖dz A‖ := by
  have t : ‖dbar A‖ ≤ ‖dz A‖ := h.trans (mul_le_of_le_one_left (norm_nonneg _) hk.le)
  have a : ‖A 1‖ ≤ 2 * ‖dz A‖ := by
    rw [show A 1 = dz A + dbar A by unfold dz dbar; ring]
    exact (norm_add_le _ _).trans (by linarith)
  have b : ‖A I‖ ≤ 2 * ‖dz A‖ := by
    have eq : I * A I = dbar A - dz A := by unfold dz dbar; ring
    have u := norm_sub_le (dbar A) (dz A)
    rw [← eq,norm_mul,norm_I,one_mul] at u
    linarith
  have t1 := (bd 1).trans (mul_le_mul_of_nonneg_left a pos)
  have t2 := (bd I).trans (mul_le_mul_of_nonneg_left b pos)
  constructor
  · rw [show dz B - dz A = ((B 1 - A 1) - I * (B I - A I)) / 2 by unfold dz; ring,
      norm_div,Complex.norm_ofNat]
    have u := norm_sub_le (B 1 - A 1) (I * (B I - A I))
    rw [norm_mul,norm_I,one_mul] at u
    linarith
  · rw [show dbar B - dbar A = ((B 1 - A 1) + I * (B I - A I)) / 2 by unfold dbar; ring,
      norm_div,Complex.norm_ofNat]
    have u := norm_add_le (B 1 - A 1) (I * (B I - A I))
    rw [norm_mul,norm_I,one_mul] at u
    linarith

/-- Quantitative coefficient comparison under a relative differential
perturbation. At a vanishing differential keep the original coefficient;
the Beltrami equation then still holds. -/
theorem close_ratio {A B : ℂ →L[ℝ] ℂ} {m : ℂ} {δ : ℝ}
    (hm : ‖m‖ < 1) (eq : dbar A = m * dz A)
    (dn : 0 ≤ δ) (ds : δ < 1/8)
    (bd : ∀ a : ℂ, ‖B a - A a‖ ≤ δ * ‖A a‖) :
    let v := if dz B = 0 then m else dbar B / dz B
    dbar B = v * dz B ∧ ‖v - m‖ ≤ 8 * δ := by
  have h : ‖dbar A‖ ≤ ‖m‖ * ‖dz A‖ := by rw [eq,norm_mul]
  obtain ⟨x,y⟩ := variation hm h dn bd
  have lo := (abs_le.mp ((abs_norm_sub_norm_le (dz B) (dz A)).trans x)).1
  by_cases az : dz A = 0
  · have bz : dz B = 0 := by
      rw [az,norm_zero,mul_zero,sub_zero] at x
      exact norm_le_zero_iff.mp x
    have abar : dbar A = 0 := by simp [eq,az]
    have bbar : dbar B = 0 := by
      rw [abar,az,norm_zero,mul_zero,sub_zero] at y
      exact norm_le_zero_iff.mp y
    simp [bz,bbar,dn]
  have ap : 0 < ‖dz A‖ := norm_pos_iff.mpr az
  have bp : 0 < ‖dz B‖ := by nlinarith
  have bz := norm_pos_iff.mp bp
  dsimp only
  rw [ite_eq_right bz]
  refine ⟨(div_mul_cancel₀ _ bz).symm,?_⟩
  rw [show dbar B / dz B - m = (dbar B - m * dz B) / dz B by field_simp, norm_div]
  apply (div_le_iff₀ bp).mpr
  have n : ‖dbar B - m * dz B‖ ≤ 4*δ*‖dz A‖ := by
    rw [show dbar B - m * dz B = (dbar B - dbar A) - m * (dz B - dz A) by rw [eq]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have e := mul_le_mul_of_nonneg_left x (norm_nonneg m)
    have e' := mul_le_mul_of_nonneg_right hm.le (show 0 ≤ 2*δ*‖dz A‖ by positivity)
    linarith
  refine n.trans ?_
  have half : ‖dz A‖ / 2 ≤ ‖dz B‖ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left half dn]



private theorem stability {A B : ℂ →L[ℝ] ℂ} {k δ : ℝ}
    (kn : 0 ≤ k) (hk : k < 1) (h : ‖dbar A‖ ≤ k * ‖dz A‖) (pos : 0 ≤ δ)
    (sm : δ < (1-k)/8) (bd : ∀ a : ℂ, ‖B a - A a‖ ≤ δ * ‖A a‖) :
    (dz B = 0 ↔ dz A = 0) ∧ ‖dbar B / dz B‖ ≤ (1+k)/2 ∧
      dbar B = dbar B / dz B * dz B := by
  obtain ⟨x,y⟩ := variation hk h pos bd
  have u := abs_le.mp ((abs_norm_sub_norm_le (dz B) (dz A)).trans x)
  have w := (abs_le.mp ((abs_norm_sub_norm_le (dbar B) (dbar A)).trans y)).2
  by_cases e : dz A = 0
  · rw [e,norm_zero,mul_zero] at u h w
    have eb := norm_le_zero_iff.mp (show ‖dz B‖ ≤ 0 by linarith)
    have ec := norm_le_zero_iff.mp (show ‖dbar B‖ ≤ 0 by linarith [norm_nonneg (dbar A)])
    simp [eb,ec,e,show (0:ℝ) ≤ (1+k)/2 by positivity]
  have a := norm_pos_iff.mpr e
  have m := mul_lt_mul_of_pos_right sm a
  have b : 0 < ‖dz B‖ := by nlinarith [mul_nonneg kn a.le]
  have nb := norm_pos_iff.mp b
  refine ⟨iff_of_false nb e,?_,(div_mul_cancel₀ _ nb).symm⟩
  rw [norm_div,div_le_iff₀ b]
  have r : ‖dz A‖ - 2 * δ * ‖dz A‖ ≤ ‖dz B‖ := by linarith
  have j := mul_le_mul_of_nonneg_left r (show 0 ≤ (1+k)/2 by positivity)
  have s := mul_le_of_le_one_left (show 0 ≤ 2 * δ * ‖dz A‖ by positivity)
    (show (1+k)/2 ≤ 1 by linarith)
  linarith


open Quasiconformal.Tensor (quotient measurable_quotient)

theorem ratio_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {t : E} (op : IsOpen U) (ht : t ∈ U) (g : ℂ → ℂ) (f : E → ℂ → ℂ)
    {k : ℝ} (kn : 0 ≤ k) (hk : k < 1)
    (h : ∀ᵐ z, ‖dbar (fderiv ℝ g z)‖ ≤ k * ‖dz (fderiv ℝ g z)‖)
    (hol : ∀ᵐ z, ∀ a : ℂ, Differentiable ℂ (fun d => fderiv ℝ (f d) z a))
    (small : ∀ᵐ z, ∀ d ∈ U, ∃ δ : ℝ, 0 ≤ δ ∧ δ < (1-k)/8 ∧
      ∀ a : ℂ, ‖fderiv ℝ (f d) z a - fderiv ℝ g z a‖ ≤ δ * ‖fderiv ℝ g z a‖) :
    ∃ m : E → Disk, Family t m ∧ ∀ d ∈ U, ∀ᵐ z,
      dbar (fderiv ℝ (f d) z) = (m d).val z * dz (fderiv ℝ (f d) z) := by
  classical
  let k' := (1+k)/2
  have kp : 0 ≤ k' := by unfold k'; positivity
  have kl : k' < 1 := by unfold k'; linarith
  have st : ∀ᵐ z, ∀ d ∈ U, (dz (fderiv ℝ (f d) z) = 0 ↔ dz (fderiv ℝ g z) = 0) ∧
      ‖quotient (f d) z‖ ≤ k' ∧
      dbar (fderiv ℝ (f d) z) = quotient (f d) z * dz (fderiv ℝ (f d) z) := by
    filter_upwards [h,small] with z hz sz d hd
    obtain ⟨δ,p,b,e⟩ := sz d hd
    exact stability kn hk hz p b e
  let r (d : E) := if d ∈ U then quotient (f d) else (0 : ℂ → ℂ)
  have bd : ∀ᵐ z, ∀ d, ‖r d z‖ ≤ k' := by
    filter_upwards [st] with z hz d
    by_cases hd : d ∈ U
    · simpa only [r,ite_eq_left hd] using (hz d hd).2.1
    simp [r,hd,kp]

  have lp (d : E) : MemLp (r d) ⊤ volume := by
    apply memLp_top_of_bound _ k' (bd.mono fun _ b => b d)
    unfold r
    split
    · exact (measurable_quotient _).aestronglyMeasurable
    exact aestronglyMeasurable_const
  let m (d : E) : Disk := ⟨(lp d).toLp (r d),mem_ball_zero_iff.mpr
    ((Lp.norm_le_of_ae_bound_top kp (by
      filter_upwards [(lp d).coeFn_toLp,bd] with z e b
      rw [e]
      exact b d)).trans_lt kl)⟩
  refine ⟨m,family_of_representatives (f := r) op ht (fun d _ => (lp d).coeFn_toLp) ?_,?_⟩
  · filter_upwards [st,hol,bd] with z sz hz bz
    refine ⟨?_,fun d => (bz d).trans kl.le⟩
    intro d hd
    by_cases e : dz (fderiv ℝ g z) = 0
    · apply (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [op.eventually_mem hd] with u hu
      simp only [r,ite_eq_left hu,quotient,(sz u hu).1.mpr e,div_zero]
    have a : Differentiable ℂ (fun u => dz (fderiv ℝ (f u) z)) :=
      by unfold dz; fun_prop
    have b : Differentiable ℂ (fun u => dbar (fderiv ℝ (f u) z)) :=
      by unfold dbar; fun_prop
    have nd : dz (fderiv ℝ (f d) z) ≠ 0 := mt (sz d hd).1.mp e
    have df : DifferentiableAt ℂ (fun u => dbar (fderiv ℝ (f u) z) / dz (fderiv ℝ (f u) z)) d := by
      simp_rw [div_eq_mul_inv]
      exact (b d).mul ((differentiableAt_inv nd).comp d (a d))
    apply df.congr_of_eventuallyEq
    filter_upwards [op.eventually_mem hd] with u hu
    simp only [r,ite_eq_left hu,quotient]
  intro d hd
  filter_upwards [st,(lp d).coeFn_toLp] with z sz eq
  change _ = (lp d).toLp (r d) z * _
  rw [eq,show r d = quotient (f d) from ite_eq_left hd]
  exact (sz d hd).2.2

end Surface.Beltrami
end
