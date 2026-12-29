/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.AhlforsBers.BeurlingDerivative
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section
/-! # The range of ∂̄ on Schwartz test functions is dense in L².

In Fourier coordinates, ∂̄ is multiplication by π i ξ. If an L²
vector annihilates that range, multiplication of the vector by ξ
vanishes as a locally integrable distribution. The single zero of ξ
has measure zero. No elliptic regularity or singular integrals are used. -/
open MeasureTheory Filter Set Topology SchwartzMap Complex LineDeriv FourierTransform
open scoped ENNReal FourierTransform LineDeriv ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers

def dbarLpLinear : 𝓢(ℂ,ℂ) →ₗ[ℂ] PlaneLp 2 :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℂ)).comp
    ((1/2:ℂ) • (lineDerivOpCLM ℂ 𝓢(ℂ,ℂ) (1:ℂ) +
      I • lineDerivOpCLM ℂ 𝓢(ℂ,ℂ) I))).toLinearMap

@[simp] theorem dbarLpLinear_apply (f : 𝓢(ℂ,ℂ)) :
    dbarLpLinear f = (schwartzDbar f).toLp 2 volume := rfl

/-- The Fourier-side range of ∂̄ is dense, including near the zero
frequency (a null set). -/
theorem denseRange_dbarLpLinear : DenseRange dbarLpLinear := by
  let S := LinearMap.range dbarLpLinear
  change Dense (S : Set (PlaneLp 2))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.orthogonal_closure]
  apply (Submodule.eq_bot_iff _).mpr
  intro h hh
  let H := fourierL2 h
  have ann (f : 𝓢(ℂ,ℂ)) : inner ℂ H ((𝓕 (schwartzDbar f)).toLp 2 volume) = 0 := by
    have e := (S.mem_orthogonal' h).mp hh (dbarLpLinear f) ⟨f,rfl⟩
    rw [dbarLpLinear_apply] at e
    rw [← SchwartzMap.toLp_fourier_eq]
    exact (fourierL2.inner_map_map h ((schwartzDbar f).toLp 2 volume)).trans e
  have loc : LocallyIntegrable (fun z : ℂ => conj (H z) * z) volume := by
    have a : MemLp (fun z : ℂ => conj (H z)) 2 volume := by
      exact (Lp.memLp H).congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable H)) (Eventually.of_forall fun z => (Complex.norm_conj (H z)).symm)
    exact (a.locallyIntegrable (by norm_num)).mul_continuous continuous_id
  have zero : ∀ᵐ z : ℂ, conj (H z) * z = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero loc
    intro g gd gs
    let G : 𝓢(ℂ,ℂ) := (gs.comp_left (by simp : (Complex.ofReal : ℝ → ℂ) 0 = 0)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp gd)
    let f : 𝓢(ℂ,ℂ) := 𝓕⁻ G
    have Hf := ann f
    rw [L2.inner_def] at Hf
    have e : (∫ z : ℂ, inner ℂ (H z) (((𝓕 (schwartzDbar f)).toLp 2 volume) z)) =
        ((Real.pi:ℂ)*I) * ∫ z : ℂ, g z • (conj (H z) * z) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(𝓕 (schwartzDbar f)).coeFn_toLp (p := 2) (by norm_num) volume] with z hz
      rw [hz, fourier_schwartzDbar, show 𝓕 f = G from fourier_fourierInv_eq G]
      change (((Real.pi:ℂ)*I)*z*(g z:ℂ)) * conj (H z) = _
      rw [Complex.real_smul]
      ring
    rw [e] at Hf
    exact (mul_eq_zero.mp Hf).resolve_left (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)
  have hz : H = 0 := by
    apply Lp.ext
    filter_upwards [zero,(volume : Measure ℂ).ae_ne (0:ℂ), Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with z e nz z0
    rw [z0]
    apply Complex.conjCLE.injective
    change conj (H z) = conj 0
    simpa using (mul_eq_zero.mp e).resolve_right nz
  exact fourierL2.injective (by simpa [H] using hz)

end Quasiconformal.AhlforsBers
end
