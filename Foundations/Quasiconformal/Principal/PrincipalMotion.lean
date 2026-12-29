/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.PrincipalCandidate
public import Foundations.Quasiconformal.Principal.Hurwitz
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

abbrev principalAt (R : ℝ) (μ : Coeff) := principalPlane (localizedDensity beurlingL2 R μ)

theorem principal_motion {μ : Coeff} {R k : ℝ} (sup : Supported R μ) (mk : ‖μ‖ ≤ k)
    (kp : 0 < k) (kl : k < 1) {ν : ℕ → Coeff}
    (bd : ∀ n, ‖ν n‖ ≤ k) (sn : ∀ n, Supported R (ν n))
    (lim : ∀ᵐ z : ℂ, Tendsto (fun n => ν n z) atTop (𝓝 (μ z)))
    (sm : ∀ n, ∃ m : ℂ → ℂ, ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧ ⇑(ν n) =ᵐ[volume] m) :
    Injective (principalAt R μ) := by
  obtain ⟨l,lk,lt⟩ := exists_between kl
  obtain ⟨θ,hθ,inst,con⟩ := exists_beurlingLp_contraction l lt (kp.trans lk).le
  let : Fact (1 ≤ ENNReal.ofReal (interpQ θ)) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (interpQ_one_le hθ)⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal (interpQ θ)) (ENNReal.ofReal (interpP θ)) :=
    (interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩).symm.ennrealOfReal
  let T := beurlingLp hθ
  let U := ball (0:ℂ) (l/k)
  have one : 1 < l/k := (one_lt_div kp).mpr lk
  have u0 : (0:ℂ) ∈ U := mem_ball_self (zero_lt_one.trans one)
  have u1 : (1:ℂ) ∈ U := by simpa [U] using one
  have small {v : Coeff} (b : ‖v‖ ≤ k) {t : ℂ} (h : t ∈ U) : ‖t • v‖ ≤ l := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans ((lt_div_iff₀ kp).mp
      (mem_ball_zero_iff.mp h)).le
  have ct {v : Coeff} (b : ‖v‖ ≤ l) : ‖v‖ * ‖T‖ < 1 :=
    (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans_lt con
  let P (v : Coeff) (t w : ℂ) := principalCandidate T R w (interpQ_one_le hθ) (interpQ_lt_two hθ) (t • v)
  have agree {v : Coeff} (b : ‖v‖ ≤ k) {t} (h : t ∈ U) : P v t = principalAt R (t • v) :=
    funext (principalCandidate_eq_principalPlane hθ R _ ((small b h).trans_lt lt) (ct (small b h)))
  have an {v : Coeff} (b : ‖v‖ ≤ k) (w : ℂ) : AnalyticOnNhd ℂ (fun t => P v t w) U := by
    intro t h
    exact (principalCandidate_analytic T R w (interpQ_one_le hθ) (interpQ_lt_two hθ)
      (t • v) (ct (small b h))).comp (f := fun s : ℂ => s • v) (analyticAt_id.smul analyticAt_const)
  intro x y e
  by_contra ne
  let D (v : Coeff) (t : ℂ) := P v t x - P v t y
  have ad {v} (b : ‖v‖ ≤ k) : AnalyticOnNhd ℂ (D v) U := (an b x).sub (an b y)
  have nb : D μ 0 ≠ 0 := by simp [D,P,principalCandidate_zero,sub_ne_zero.mpr ne]
  have nz (n : ℕ) (z : ℂ) (hz : z ∈ U) : D (ν n) z ≠ 0 := by
    obtain ⟨m,dm,cm,eq⟩ := sm n
    have rep : ⇑(z • ν n) =ᵐ[volume] fun w => z * m w :=
      (Lp.coeFn_smul z (ν n)).trans (eq.mono fun w h => congrArg (z * ·) h)
    have h := principalPlane_homeomorph_C2 (contDiff_const.mul (dm.of_le (by simp)))
      (show HasCompactSupport (fun w => z * m w) from HasCompactSupport.mul_left (f := fun _ => z) cm) rep ((small (bd n) hz).trans_lt lt) R ((sn n).smul z)
    unfold D
    rw [agree (bd n) hz]
    exact sub_ne_zero.mpr (h.1.injective.ne ne)
  have endpt : D μ 1 = 0 := by unfold D; rw [agree mk u1,one_smul,e,sub_self]
  refine noncollision isOpen_ball (convex_ball (0:ℂ) _).isPreconnected (ad mk) u0 nb
    (F := fun n => D (ν n)) (fun n => ad (bd n)) nz ?_ 1 u1 endpt
  intro φ mono z hz t ht tz
  have ae : ∀ᵐ w : ℂ, Tendsto (fun n => (z n • ν (φ n) : Coeff) w) atTop (𝓝 ((t • μ : Coeff) w)) := by
    filter_upwards [lim,Lp.coeFn_smul t μ,ae_all_iff.mpr (fun n => Lp.coeFn_smul (z n) (ν (φ n)))] with w h a b
    rw [a]
    exact (tz.smul (h.comp mono.tendsto_atTop)).congr' (Eventually.of_forall fun n => (b n).symm)
  have d := density_stable T ENNReal.ofReal_ne_top (fun n => small (bd (φ n)) (hz n))
    (small mk ht) (fun n => (sn (φ n)).smul (z n)) (sup.smul t) ae con
  have val (w : ℂ) : Tendsto (fun n => P (ν (φ n)) (z n) w) atTop (𝓝 (P μ t w)) :=
    tendsto_const_nhds.add (((principalEval (p := ENNReal.ofReal (interpP θ)) R w
      (interpQ_one_le hθ) (interpQ_lt_two hθ)).continuous.tendsto _).comp d)
  exact (val x).sub (val y)

end Quasiconformal.AhlforsBers
end
