/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.MRMTDefinitions
public import Foundations.TeichmullerSpaces.Gardiner.SphereKernel
@[expose] public section
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Manifold Thurston.Sphere OnePoint unitInterval
noncomputable section
namespace Teichmuller.Gardiner
open Surface.Beltrami Surface.SphereQuadratic
def normalizedKernel (w z : ℂ) : ℂ := w*(w-1)/(z*(z-1)*(z-w))

theorem normalizedKernel_integrable_all (η : Coeff) (w : ℂ) :
    Integrable (fun z : ℂ => η z * normalizedKernel w z) := by
  let P : Set Y := {∞, ((0:ℂ):Y), ((1:ℂ):Y), (w:Y)}
  have hp : P.Finite := by simp [P]
  have hi : ∞ ∈ P := by simp [P]
  have h0 : (0:ℂ) ∈ nodes hp := (mem_nodes hp _).mpr (by simp [P])
  have h1 : (1:ℂ) ∈ nodes hp := (mem_nodes hp _).mpr (by simp [P])
  have hw : w ∈ nodes hp := (mem_nodes hp _).mpr (by simp [P])
  exact normalized_kernel_integrable hp hi h0 h1 hw η

/-- The normalized Cauchy velocity. The sign is fixed by the kernel
1/(z-w), rather than 1/(w-z). -/
def rayVelocity (η : Coeff) (w : ℂ) : ℂ :=
  -(1/(Real.pi:ℂ)) * ∫ z : ℂ, η z * normalizedKernel w z

theorem rayVelocity_zero (η : Coeff) : rayVelocity η 0 = 0 := by simp [rayVelocity,normalizedKernel]
theorem rayVelocity_one (η : Coeff) : rayVelocity η 1 = 0 := by simp [rayVelocity,normalizedKernel]

theorem rayVelocity_linear (η ξ : Coeff) (w : ℂ) :
    rayVelocity (η+ξ) w = rayVelocity η w + rayVelocity ξ w := by
  unfold rayVelocity
  rw [← mul_add,← integral_add (normalizedKernel_integrable_all η w)
    (normalizedKernel_integrable_all ξ w)]
  apply congrArg (fun c : ℂ => -(1/(Real.pi:ℂ)) * c)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add η ξ] with z e
  rw [Pi.add_apply] at e
  change (η+ξ : Coeff) z * normalizedKernel w z =
    η z * normalizedKernel w z + ξ z * normalizedKernel w z
  rw [e,add_mul]

theorem rayVelocity_smul (η : Coeff) (a w : ℂ) :
    rayVelocity (a • η) w = a * rayVelocity η w := by
  have h : (∫ z : ℂ, (a • η : Coeff) z * normalizedKernel w z) =
      a * ∫ z : ℂ, η z * normalizedKernel w z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a η] with z e
    rw [e,Pi.smul_apply,smul_eq_mul,mul_assoc]
  unfold rayVelocity
  rw [h]
  ring

end Teichmuller.Gardiner
end
