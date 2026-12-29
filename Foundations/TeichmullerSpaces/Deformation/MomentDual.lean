/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.PositionFiber
public import Foundations.TeichmullerSpaces.InfinitesimalInput

@[expose] public section
open Surface Thurston Thurston.Sphere Set Function Filter Topology MeasureTheory
open scoped Thurston.Sphere OnePoint Manifold ContDiff
noncomputable section
namespace Teichmuller.Deformation
open Surface.SphereQuadratic Surface.Beltrami Gardiner
variable {P E : Set Y}

/-- The real parts determine a complex-linear functional. -/
theorem complex_dual_ext {V : Type} [AddCommGroup V] [Module ℂ V]
    {f g : V →ₗ[ℂ] ℂ} (h : ∀ q, (f q).re = (g q).re) : f = g := by
  ext q
  apply Complex.ext
  · exact h q
  · have i := h (Complex.I • q)
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,Complex.I_mul_re,Complex.I_mul_re] at i
    exact neg_injective i

theorem moment_re (hp : P.Finite) (v : Coeff) (q : Q P) :
    (moment hp v q).re = sphereTest v q := by
  have it : Integrable (fun z : ℂ => v z * coeff q z) :=
    (coeff_integrable hp q).mul_of_top_right (Lp.memLp v)
  have r : (∫ z : ℂ, (v z * coeff q z).re) = (∫ z : ℂ, v z * coeff q z).re := integral_re it
  change (2 * ∫ z : ℂ, v z * coeff q z).re = _
  simp only [sphereTest,test,one_mul,r]
  simp [Complex.mul_re]

def moments (hp : P.Finite) : Coeff →ₗ[ℂ] (Q P →ₗ[ℂ] ℂ) where
  toFun := moment hp
  map_add' := by
    intro v w
    apply complex_dual_ext
    intro q
    rw [LinearMap.add_apply,Complex.add_re,moment_re,moment_re,moment_re,sphereTest_μ_add hp]
  map_smul' := by
    intro a v
    apply LinearMap.ext
    intro q
    change 2 * (∫ z : ℂ, (a • v : Coeff) z * coeff q z) = a * (2 * ∫ z : ℂ, v z * coeff q z)
    rw [mul_left_comm a]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a v] with z h
    rw [h,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem realize_moments (hp : P.Finite) (fe : E.Finite) (l : Q P →ₗ[ℂ] ℂ) :
    ∃ v : fields E, moments hp v.val = l := by
  obtain ⟨v,h⟩ := smooth_realize hp fe ((2:ℂ)⁻¹ • l)
  refine ⟨v,LinearMap.ext fun q => ?_⟩
  change 2 * (∫ z : ℂ, v.val z * coeff q z) = _
  rw [h,LinearMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]

/-- A surjective derivative factoring through the moments identifies the
coordinate space with the cotangent dual by equal finite dimensions. -/
theorem dual_of_kernel {n : ℕ} (hp : P.Finite) (card : n = P.ncard - 3)
    (D : Coeff →L[ℂ] (Fin n → ℂ)) (onto : Surjective D)
    (ker : ∀ v, (∀ q : Q P, sphereTest v q = 0) → D v = 0) :
    letI := sphereNormedGroup hp
    letI := sphereNormedSpace hp
    ∃ e : (Fin n → ℂ) ≃L[ℂ] (Q P →L[ℂ] ℂ),
      ∀ v q, (e (D v) q).re = sphereTest v q := by
  let := sphereNormedGroup hp
  let := sphereNormedSpace hp
  let : FiniteDimensional ℂ (Q P) := sphereFiniteDimensionalComplex
  have sur : Surjective (moments hp) := by
    intro l
    obtain ⟨v,h⟩ := realize_moments hp finite_empty l
    exact ⟨v.val,h⟩
  obtain ⟨R,r⟩ := (moments hp).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  let J := D.toLinearMap.comp R
  have act (v : Coeff) : J (moments hp v) = D v := by
    apply sub_eq_zero.mp
    change D (R (moments hp v)) - D v = 0
    rw [← map_sub]
    apply ker
    intro q
    rw [← moment_re hp]
    change (moments hp _ q).re = 0
    rw [map_sub,show moments hp (R (moments hp v)) = moments hp v from
      LinearMap.congr_fun r _,sub_self]
    rfl
  have rank : Module.finrank ℂ (Q P →ₗ[ℂ] ℂ) = Module.finrank ℂ (Fin n → ℂ) := by
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one,
      (Polynomial.degreeLTEquiv ℂ (P.ncard-3)).finrank_eq,Module.finrank_pi,Module.finrank_pi,
      Fintype.card_fin,Fintype.card_fin,card]
  have sj : Surjective J := by
    intro b
    obtain ⟨v,rfl⟩ := onto b
    exact ⟨_,act v⟩
  have bj : Bijective J := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr sj,sj⟩
  let e := (LinearEquiv.ofBijective J bj).symm.trans LinearMap.toContinuousLinearMap
  refine ⟨e.toContinuousLinearEquiv,fun v q => ?_⟩
  rw [← act]
  have eq : e (J (moments hp v)) = (moments hp v).toContinuousLinearMap :=
    congrArg LinearMap.toContinuousLinearMap
      ((LinearEquiv.ofBijective J bj).symm_apply_apply (moments hp v))
  change (e (J (moments hp v)) q).re = _
  rw [eq]
  exact moment_re hp v q

theorem smooth_onto {n : ℕ} (hp : P.Finite) (fe : E.Finite)
    (D : Coeff →L[ℂ] (Fin n → ℂ)) :
    letI := sphereNormedGroup hp
    letI := sphereNormedSpace hp
    ∀ e : (Fin n → ℂ) ≃L[ℂ] (Q P →L[ℂ] ℂ),
      (∀ v q, (e (D v) q).re = sphereTest v q) → Surjective (D.comp (fields E).subtypeL) := by
  let := sphereNormedGroup hp
  let := sphereNormedSpace hp
  intro e eq b
  obtain ⟨v,h⟩ := realize_moments hp fe (e b).toLinearMap
  refine ⟨v,e.injective ?_⟩
  apply ContinuousLinearMap.coe_injective
  apply complex_dual_ext
  intro q
  change (e (D v.val) q).re = ((e b).toLinearMap q).re
  rw [eq,← h]
  exact (moment_re hp _ _).symm

end Teichmuller.Deformation
end
