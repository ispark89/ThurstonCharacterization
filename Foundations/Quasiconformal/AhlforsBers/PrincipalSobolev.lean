/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.PrincipalWeakPlane
public import Foundations.Quasiconformal.AhlforsBers.PrincipalWeak
public import Foundations.Quasiconformal.Beltrami.AECompose

@[expose] public section
/-! # Factor the actual principal weak solution through the MRMT map. -/
open MeasureTheory Set Filter Topology Complex Metric
open scoped ENNReal
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami
variable {θ : ℝ} [Fact (1 ≤ ENNReal.ofReal (interpP θ))]

theorem principalPlane_factors (hθ : θ ∈ Ioo (0:ℝ) 1) (R : ℝ) (μ : Coeff)
    (small : ‖μ‖ < 1) (contract : ‖μ‖ * ‖beurlingLp hθ‖ < 1) :
    Differentiable ℂ (principalPlane (localizedDensity beurlingL2 R μ) ∘
      (planeSolution ⟨diskCoeff R μ,mem_ball_zero_iff.mpr ((diskCoeff_norm R μ).trans_lt small)⟩).symm) := by
  let ν : Disk := ⟨diskCoeff R μ,mem_ball_zero_iff.mpr ((diskCoeff_norm R μ).trans_lt small)⟩
  let g := planeSolution ν
  let f := localizedDensity beurlingL2 R μ
  let U := principalPlane f
  have h2 : ‖μ‖ * ‖beurlingL2‖ < 1 := by
    exact (mul_le_mul_of_nonneg_left beurlingL2_opNorm (norm_nonneg _)).trans_lt (by simpa using small)
  have hs := localizedDensity_support beurlingL2 R μ h2
  have hp := localizedDensity_two_memLp hθ R μ small contract
  have hpq := interp_holderConjugate ⟨hθ.1.le,hθ.2.le⟩
  have sob := principalPlane_sobolev hpq (interpQ_lt_two hθ) f hp R hs
  have cu : Continuous U := continuous_id.add (cauchyPotential_continuous hpq (interpQ_lt_two hθ) hp R hs)
  have fac := sob.factor isOpen_univ cu.continuousOn (plane_admissible ν) g.injective.injOn
    (fun op _ => g.isOpenMap _ op) (w := U ∘ g.symm)
    (fun z _ => by change U (g.symm (g z)) = U z; rw [Homeomorph.symm_apply_apply]) (μ := ⇑ν.val) (by
      filter_upwards [ae_bound ν.val, (solves ν).2,localizedDensity_eq_ae R μ small] with z b e v _
      refine ⟨b.trans_lt ((diskCoeff_norm R μ).trans_lt small),?_,e.2⟩
      change (1+(beurlingL2 f z+f z)+I*(I+I*(beurlingL2 f z-f z)))/2 =
        diskCoeff R μ z*((1+(beurlingL2 f z+f z)-I*(I+I*(beurlingL2 f z-f z)))/2)
      calc
        _ = f z := by ring_nf; rw [I_sq]; ring
        _ = diskCoeff R μ z * (1+beurlingL2 f z) := v
        _ = _ := by ring_nf; rw [I_sq]; ring)
  intro w
  obtain ⟨z,rfl⟩ := g.surjective w
  exact fac z (mem_univ z)

end Quasiconformal.AhlforsBers
end
