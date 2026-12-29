/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.QuotientMetric
public import Foundations.TeichmullerSpaces.Gardiner.SpherePairing

@[expose] public section
open Surface Thurston Thurston.Sphere Set Filter Function Topology
open scoped Thurston.Sphere OnePoint
noncomputable section
namespace Teichmuller.Deformation
open Surface.SphereQuadratic Surface.Beltrami Teichmuller.Gardiner

/-- The full coefficient pairing is a metric quotient. In particular the
linear lifting estimate used by the local comparison costs an arbitrarily
small factor above one. -/
theorem sphere_quotient {P : Set Y} (hp : P.Finite) :
    letI := sphereNormedGroup hp
    letI := sphereNormedSpace hp
    ∀ (L : Coeff →L[ℂ] (Q P →L[ℂ] ℂ)), (∀ u q, (L u q).re = 2 * test q u 1) →
      (∀ u, ‖L u‖ ≤ ‖u‖) ∧
      ∀ b : ℝ, 1 < b → ∀ w, ∃ u, L u = w ∧ ‖u‖ ≤ b * ‖w‖ := by
  let := sphereNormedGroup hp
  let := sphereNormedSpace hp
  let := NormedSpace.restrictScalars ℝ ℂ (Q P)
  let : FiniteDimensional ℂ (Q P) := sphereFiniteDimensionalComplex
  let : FiniteDimensional ℝ (Q P) := Module.Finite.trans ℂ (Q P)
  intro L pair
  constructor
  · intro u
    apply (L u).opNorm_le_bound (norm_nonneg _)
    intro q
    have h : (L u (phase (L u q) • q)).re ≤ ‖u‖ * ‖phase (L u q) • q‖ := by
      rw [pair]
      exact (le_abs_self _).trans (sphereTest_bound hp u _)
    rw [map_smul,smul_eq_mul,phase_mul,Complex.ofReal_re,norm_smul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (phase_bound _)) (norm_nonneg _))
  · intro b hb w
    by_cases z : w = 0
    · subst w; exact ⟨0,map_zero _,by simp⟩
    let w' := Complex.reCLM.comp (w.restrictScalars ℝ)
    have bd : ‖w'‖ ≤ ‖w‖ := by
      apply w'.opNorm_le_bound (norm_nonneg _)
      intro q
      change ‖(w q).re‖ ≤ ‖w‖ * ‖q‖
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (w.le_opNorm _)
    obtain ⟨u,hu⟩ := (spherePairing hp).surjective w'
    have gap : ‖(spherePairing hp).eval u‖ < b * ‖w‖ := by
      rw [hu]
      exact bd.trans_lt (lt_mul_of_one_lt_left (norm_pos_iff.mpr z) hb)
    obtain ⟨v,hv,n⟩ := (spherePairing hp).exists_smaller u gap
    have re (q : Q P) : (L v q).re = (w q).re :=
      (pair v q).trans (DFunLike.congr_fun (hv.trans hu) q)
    refine ⟨v,ContinuousLinearMap.ext fun q => Complex.ext (re q) ?_,n.le⟩
    have a := re (Complex.I • q)
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,Complex.I_mul_re,Complex.I_mul_re] at a
    exact neg_injective a

/-- Transfer the first-order norm comparison from the Beltrami ball to the
marked sphere in a chart with the prescribed cotangent pairing. -/
theorem metricChart_of_sphere {X : Type*} [MetricSpace X] {P : Set Y}
    (hp : P.Finite) (p : Coeff → X) :
    letI := sphereNormedGroup hp
    letI := sphereNormedSpace hp
    ∀ (c : X → (Q P →L[ℂ] ℂ)) (L : Coeff →L[ℂ] (Q P →L[ℂ] ℂ)),
    HasStrictFDerivAt (c ∘ p) L 0 →
    (∀ u q, (L u q).re = 2 * test q u 1) →
    (∃ U ∈ 𝓝 (p 0), InjOn c U) →
    (∀ b : ℝ, 1 < b → ∀ᶠ q : Coeff × Coeff in 𝓝 (0,0),
      dist (p q.1) (p q.2) ≤ b * dist q.1 q.2) →
    (∀ b : ℝ, 1 < b → ∀ V ∈ 𝓝 (0:Coeff), ∀ᶠ q : X × X in 𝓝 (p 0,p 0),
      ∃ u ∈ V, ∃ v ∈ V, p u = q.1 ∧ p v = q.2 ∧ dist u v ≤ b * dist q.1 q.2) →
    MetricChart c (p 0) := by
  let := sphereNormedGroup hp
  let := sphereNormedSpace hp
  intro c L d pair
  obtain ⟨bound,lift⟩ := sphere_quotient hp L pair
  exact metricChart_of_quotient d bound lift

end Teichmuller.Deformation
end
