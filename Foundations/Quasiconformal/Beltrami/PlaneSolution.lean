/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.AffineLocus
public import Foundations.Quasiconformal.BeltramiEquation

@[expose] public section
/-! # The normalized Ahlfors–Bers solution in the affine plane -/

open Thurston Thurston.Sphere Set Filter Topology
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Beltrami

/-- Normalization at infinity makes the affine restriction a homeomorphism. -/
def planeSolution (μ : Disk) : ℂ ≃ₜ ℂ :=
  let u := (solution μ).val
  have hu : u ∞ = ∞ := (normalized μ).2.2
  have hi : u.symm ∞ = ∞ := u.symm_apply_eq.mpr hu.symm
  { toFun := affine u
    invFun := affine u.symm
    left_inv := fun z => by
      change south (u.symm (south.symm (south (u ↑z)))) = z
      rw [south.left_inv (finite_image hu z),u.symm_apply_apply,south_coe]
    right_inv := fun z => by
      change south (u (south.symm (south (u.symm ↑z)))) = z
      rw [south.left_inv (finite_image hi z),u.apply_symm_apply,south_coe]
    continuous_toFun := affine_continuous hu
    continuous_invFun := affine_continuous hi }

theorem planeSolution_apply (μ : Disk) (z : ℂ) :
    planeSolution μ z = affine (solution μ).val z := rfl

end Surface.Beltrami
end
