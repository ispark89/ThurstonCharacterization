/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.CommonApprox

@[expose] public section
open MeasureTheory Set Filter Topology Complex
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers

theorem pair_approx_tendsto (F G : PlaneLp 2) :
    Tendsto (fun n => ENNReal.ofReal ‖bilinearL2
      (beurlingL2 (commonApproxLp F (Lp.memLp F) n)) (commonApproxLp G (Lp.memLp G) n)‖)
      atTop (𝓝 (ENNReal.ofReal ‖bilinearL2 (beurlingL2 F) G‖)) := by
  have cpair : Continuous (fun a : PlaneLp 2 × PlaneLp 2 => ENNReal.ofReal ‖bilinearL2 (beurlingL2 a.1) a.2‖) :=
    ENNReal.continuous_ofReal.comp (((bilinearL2.continuous.comp (beurlingL2.continuous.comp continuous_fst)).clm_apply continuous_snd).norm)
  have hh : Tendsto (fun n : ℕ => (commonApproxLp F (Lp.memLp F) n,
      commonApproxLp G (Lp.memLp G) n)) atTop (𝓝 (F,G)) :=
    (commonApproxLp_tendsto_two F).prodMk_nhds (commonApproxLp_tendsto_two G)
  simpa only [Function.comp_def] using (cpair.tendsto (F,G)).comp hh

theorem pair_bound_of_simple {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ ∞) (hq : q ≠ ∞) {C : ℝ} (_Cnn : 0 ≤ C)
    (simpleBound : ∀ (s t : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume) (ht : MemLp t 2 volume),
      ENNReal.ofReal ‖bilinearL2 (beurlingL2 (hs.toLp s)) (ht.toLp t)‖ ≤
      ENNReal.ofReal C * (eLpNorm (hs.toLp s) p volume * eLpNorm (ht.toLp t) q volume))
    (F G : PlaneLp 2) (hF : MemLp F p volume) (hG : MemLp G q volume) :
    ENNReal.ofReal ‖bilinearL2 (beurlingL2 F) G‖ ≤
       ENNReal.ofReal C * (eLpNorm F p volume * eLpNorm G q volume) := by
  have limP := commonApprox_eLpNorm_tendsto F hp hF
  have limQ := commonApprox_eLpNorm_tendsto G hq hG
  have limPQ := ENNReal.Tendsto.mul limP (Or.inr hG.eLpNorm_ne_top) limQ (Or.inr hF.eLpNorm_ne_top)
  have limR := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal C))
    (Or.inr (ENNReal.mul_ne_top hF.eLpNorm_ne_top hG.eLpNorm_ne_top)) limPQ (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto' (pair_approx_tendsto F G) limR (fun n =>
    simpleBound (commonApprox F n) (commonApprox G n)
      (commonApprox_memLp F (Lp.memLp F) n) (commonApprox_memLp G (Lp.memLp G) n))

theorem nearTwo_pair_bound (F G : PlaneLp 2) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (hF : MemLp F (ENNReal.ofReal (interpP θ)) volume)
    (hG : MemLp G (ENNReal.ofReal (interpQ θ)) volume) :
    ENNReal.ofReal ‖bilinearL2 (beurlingL2 F) G‖ ≤
      ENNReal.ofReal (beurlingFourConstant^θ) *
        (eLpNorm F (ENNReal.ofReal (interpP θ)) volume *
          eLpNorm G (ENNReal.ofReal (interpQ θ)) volume) := by
  have hpq := interp_holderConjugate hθ
  have : Fact (1 ≤ ENNReal.ofReal (interpP θ)) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hpq.lt.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (interpQ θ)) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  exact pair_bound_of_simple ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (Real.rpow_nonneg beurlingFourConstant_nonneg _) (fun s t hs ht => simple_pair_bound s t hs ht hθ)
    F G hF hG

theorem beurling_sharp_eLpNorm (F : PlaneLp 2) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hF : MemLp F (ENNReal.ofReal (interpP θ)) volume) :
    eLpNorm (beurlingL2 F) (ENNReal.ofReal (interpP θ)) volume ≤
      ENNReal.ofReal (beurlingFourConstant^θ) * eLpNorm F (ENNReal.ofReal (interpP θ)) volume := by
  have hc : θ ∈ Icc (0:ℝ) 1 := ⟨hθ.1.le,hθ.2.le⟩
  have hp : 2 < interpP θ := by
    unfold interpP
    rw [lt_div_iff₀ (by linarith [hθ.2] : 0 < 2-θ)]
    linarith [hθ.1]
  apply dualNorm_le_of_pair (beurlingL2 F) hp (interp_holderConjugate hc)
  intro G hG
  exact (nearTwo_pair_bound F G hc hF hG).trans_eq (mul_assoc _ _ _).symm

theorem beurling_sharp_memLp (F : PlaneLp 2) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hF : MemLp F (ENNReal.ofReal (interpP θ)) volume) :
    MemLp (beurlingL2 F) (ENNReal.ofReal (interpP θ)) volume := by
  have hpq := interp_holderConjugate (θ := θ) ⟨hθ.1.le,hθ.2.le⟩
  apply (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos)).mpr
  exact (beurling_sharp_eLpNorm F hθ hF).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.eLpNorm_lt_top)

end Quasiconformal.AhlforsBers
end
