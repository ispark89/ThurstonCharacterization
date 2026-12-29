/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ShorteningStep

@[expose] public section
noncomputable section
namespace Teichmuller.Hubbard.ShorteningData
variable {Y : Type} (B : ShorteningData Y)
  {N i : ℕ} {p q : ℕ → Y}
open Topology Filter

/-- A strictly concave barrier for the averaging operator with fixed endpoints. -/
private def weight (N i : ℕ) : ℝ := 1 + (i:ℝ)*((N:ℝ)-i)

private theorem positive (h : i ≤ N) : 1 ≤ weight N i :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h)))

private def rate (N : ℕ) : ℝ := 1 - 1/(1 + (N:ℝ)^2)

private theorem rate_nonneg (N : ℕ) : 0 ≤ rate N := by
  unfold rate
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 1 + (N:ℝ)^2)).mpr
    (by nlinarith [sq_nonneg (N:ℝ)]))

private theorem weight_avg (h : i+1 < N) :
    (weight N i + weight N (i+2))/2 ≤ rate N * weight N (i+1) := by
  have eq : (weight N i + weight N (i+2))/2 = weight N (i+1)-1 := by
    unfold weight; push_cast; ring
  rw [eq,rate,sub_mul,one_mul,one_div,← div_eq_inv_mul]
  suffices weight N (i+1)/(1+(N:ℝ)^2) ≤ 1 by linarith
  apply (div_le_iff₀ (by positivity)).mpr
  have le : ((i+1:ℕ):ℝ) ≤ N := by exact_mod_cast h.le
  unfold weight
  nlinarith [mul_le_mul_of_nonneg_right le (show 0 ≤ (N:ℝ) by positivity)]

theorem close_limit (c : B.close N p q) (hi : i ≤ N) :
    Tendsto (fun k : ℕ => B.d ((B.smooth N)^[k] p i) ((B.smooth N)^[k] q i)) atTop (𝓝 0) := by
  have rp := rate_nonneg N
  have rlt : rate N < 1 := sub_lt_self _ (by positivity)
  have bd (k : ℕ) (j : ℕ) (hj : j ≤ N) :
      B.d ((B.smooth N)^[k] p j) ((B.smooth N)^[k] q j) ≤ B.ρ * (rate N)^k * weight N j := by
    have ρp := B.pos
    induction k generalizing j with
    | zero =>
      simp only [Function.iterate_zero_apply,pow_zero,mul_one]
      exact (c.2.2.2.2 _ hj).trans (le_mul_of_one_le_right ρp.le (positive hj))
    | succ k ih =>
      have d := B.iter_close c k
      have nn := (show (0:ℝ) ≤ 1 by norm_num).trans (positive hj)
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      rcases hj.eq_or_lt with e|l
      · subst j; rw [B.smooth_end,B.smooth_end,d.2.2.2.1,B.refl]; positivity
      cases j with
      | zero => rw [B.smooth_zero,B.smooth_zero,d.2.2.1,B.refl]; positivity
      | succ j =>
        have a := ih j (by omega)
        have b := ih (j+2) (by omega)
        have w := mul_le_mul_of_nonneg_left (weight_avg l)
          (by positivity : 0 ≤ B.ρ * rate N ^ k)
        refine (B.smooth_avg d l).trans ?_
        rw [pow_succ]
        linarith
  exact squeeze_zero (fun _ => B.nonneg _ _) (fun k => bd k i hi)
    (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one rp rlt).const_mul B.ρ).mul_const (weight N i))

theorem chain_limit (h : Relation.EqvGen (B.close N) p q) (hi : i ≤ N) :
    Tendsto (fun k : ℕ => B.d ((B.smooth N)^[k] p i) ((B.smooth N)^[k] q i)) atTop (𝓝 0) := by
  induction h with
  | rel _ _ c => exact B.close_limit c hi
  | refl a => simp [B.refl]
  | symm a b _ ih =>
    exact ih.congr' (Eventually.of_forall fun _ => B.symm _ _)
  | trans a b c _ _ ab bc =>
    have lim := ab.add bc
    rw [add_zero] at lim
    refine squeeze_zero' (Eventually.of_forall fun _ => B.nonneg _ _) ?_ lim
    filter_upwards [ab.eventually (gt_mem_nhds B.pos),bc.eventually (gt_mem_nhds B.pos)] with k l r
    exact B.adjacent (le_of_lt l) (le_of_lt r)

theorem transport_valid (h : Relation.EqvGen (B.close N) p q) :
    B.valid N p ↔ B.valid N q := by
  induction h with
  | rel _ _ c => exact iff_of_true c.1 c.2.1
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ab bc => exact ab.trans bc

theorem shortest (v : B.valid N p) (s : B.straight N p)
    (h : Relation.EqvGen (B.close N) p q) : B.len N p ≤ B.len N q := by
  let Q := fun k : ℕ => (B.smooth N)^[k] q
  have vq := (B.transport_valid h).mp v
  have lim (j : ℕ) (hj : j ≤ N) :
      Tendsto (fun k => B.d (p j) (Q k j)) atTop (𝓝 0) := by
    have fixed (k : ℕ) : (B.smooth N)^[k] p = p := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',ih,B.smooth_fixed s]
    simpa only [fixed,Q] using B.chain_limit h hj
  let err := fun i k => B.d (p i) (Q k i) + B.d (p (i+1)) (Q k (i+1))
  have e : Tendsto (fun k => ∑ i ∈ Finset.range N, err i k) atTop (𝓝 0) := by
    have l := tendsto_finsetSum (f := err) (a := fun _ => (0:ℝ)) (Finset.range N)
      (fun i hi => by
        have il := Finset.mem_range.mp hi
        simpa [err] using (lim i il.le).add (lim (i+1) il))
    simpa using l
  have bounds (i : ℕ) (hi : i ∈ Finset.range N) :
      ∀ᶠ k in atTop, B.d (p i) (p (i+1)) ≤ B.d (Q k i) (Q k (i+1)) + err i k := by
    have il := Finset.mem_range.mp hi
    have good (k : ℕ) : B.valid N (Q k) := by
      induction k with
      | zero => exact vq
      | succ k ih =>
        unfold Q; rw [Function.iterate_succ_apply']; exact B.smooth_valid ih
    filter_upwards [(lim i il.le).eventually (gt_mem_nhds B.pos),
      (lim (i+1) il).eventually (gt_mem_nhds B.pos)] with k ha hb
    have l := B.adjacent (le_of_lt ha) (good k i il)
    have r := B.triangle (p i) (Q k (i+1)) (p (i+1))
      (by linarith [good k i il,le_of_lt ha,B.pos])
      (by rw [B.symm]; linarith [le_of_lt hb,B.pos])
    rw [B.symm (Q k (i+1)) (p (i+1))] at r
    unfold err
    linarith
  apply ge_of_tendsto (by simpa using e.const_add (B.len N q) :
    Tendsto (fun k => B.len N q + ∑ i ∈ Finset.range N, err i k) atTop (𝓝 (B.len N q)))
  filter_upwards [(eventually_all_finset (Finset.range N)).mpr bounds] with k hk
  have le := Finset.sum_le_sum hk
  rw [Finset.sum_add_distrib] at le
  exact le.trans (add_le_add_left (B.iter_len vq k) _)

end Teichmuller.Hubbard.ShorteningData
