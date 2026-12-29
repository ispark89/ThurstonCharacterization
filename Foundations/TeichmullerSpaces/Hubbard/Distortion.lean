/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.Equality
public import Foundations.Quasiconformal.Rings.UnitRigidity
public import Foundations.TeichmullerSpaces.Hubbard.Defs
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteZeros19

@[expose] public section
/-! # The operator inequality in a quadratic differential frame

In a preferred source chart choose a square root d of the *negative*
of the source coefficient. This convention agrees with TensorOf and
turns the stretching direction into the real axis. The target chart
can carry an arbitrary positive length density.
-/
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Complex
open Surface.Weyl Surface.Beltrami Quasiconformal.Tensor
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Hubbard

theorem parts (T : ℂ →L[ℝ] ℂ) (u : ℂ) :
    T u = dz T * u + dbar T * conj u := by
  have e : u = u.re • (1 : ℂ) + u.im • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    T u = T (u.re • (1 : ℂ) + u.im • I) := congrArg T e
    _ = _ := by
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
      apply Complex.ext <;> simp [dz,dbar] <;> ring

theorem op_bound (T : ℂ →L[ℝ] ℂ) : ‖T‖ ≤ ‖dz T‖ + ‖dbar T‖ := by
  refine T.opNorm_le_bound (by positivity) (fun z => ?_)
  rw [parts T z,add_mul]
  exact (norm_add_le _ _).trans (by simp)

theorem sharp_operator {L : ℝ} (one : 1 ≤ L) {T : ℂ →L[ℝ] ℂ}
    (h : ‖dbar T‖ ≤ (L-1)/(L+1) * ‖dz T‖) :
    ‖T‖^2 ≤ L * jac T := by
  have H := h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < L+1)] at H
  have le : ‖dz T‖ + ‖dbar T‖ ≤ L * (‖dz T‖ - ‖dbar T‖) := by linarith
  rw [jac_eq, sq_sub_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (op_bound T) 2).trans ?_
  rw [pow_two,← mul_assoc, mul_comm L, mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ ‖dz T‖ + ‖dbar T‖)]

theorem sharp_frame {L : ℝ} (one : 1 ≤ L) {T : ℂ →L[ℝ] ℂ} {d : ℂ} (nd : d ≠ 0)
    (h : ‖dbar (T.comp (scale d))‖ ≤ (L-1)/(L+1) * ‖dz (T.comp (scale d))‖) :
    ‖T‖^2 ≤ L * jac T := by
  have app (x : ℂ) : (T.comp (scale d)) x = T (x * d) := rfl
  have chain : dz (T.comp (scale d)) = dz T * d ∧
      dbar (T.comp (scale d)) = dbar T * conj d := by
    simp only [dz,dbar,app,one_mul,parts T d,parts T (I*d)]
    constructor <;> apply Complex.ext <;> simp <;> ring
  rw [chain.1, chain.2,norm_mul,norm_mul,Complex.norm_conj,← mul_assoc] at h
  exact sharp_operator one (le_of_mul_le_mul_right h (norm_pos_iff.mpr nd))

theorem horizontal_bound (T : ℂ →L[ℝ] ℂ) : ‖T 1‖ ≤ ‖T‖ := by
  simpa using T.le_opNorm 1

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

/-- The qualitative orientation bound supplies the sign at all differentiability
points outside a null set. The ring estimate then gives the sharp constant. -/
theorem preferred_sharp (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (g : X ≃ₜ Z) (orient : IsOrientationPreservingMarking (b.trans g))
    {L : ℝ} (qc : RingQC L g) (x : X) (y : Z) :
    ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source →
      bound ((L-1)/(L+1)) (chartAt ℂ y ∘ g ∘ (chartAt ℂ x).symm) z := by
  obtain ⟨k,_,lt,bd⟩ := preferred_bounds b pos g orient qc
  let a := chartAt ℂ x
  let d := chartAt ℂ y
  let D := a.target ∩ (g ∘ a.symm) ⁻¹' d.source
  have op : IsOpen D := (g.continuous.comp_continuousOn a.symm.continuousOn).isOpen_inter_preimage
    a.open_target d.open_source
  have da : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a.symm a.target := (localParam x).hol
  obtain ⟨r,c,i⟩ := qc.patch (da.mono (show D ⊆ a.target from inter_subset_left))
    (a.symm.injOn.mono inter_subset_left) y (fun _ h => h.2)
  filter_upwards [bd x y] with z hz ha hb
  obtain ⟨df,le⟩ := hz ha hb
  refine ⟨df,r.sharp_ratio op c i z ⟨ha,hb⟩ df ?_⟩
  rw [jac_eq]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
    (le.trans (mul_le_of_le_one_left (norm_nonneg _) lt.le)) 2)

end Teichmuller.Hubbard
