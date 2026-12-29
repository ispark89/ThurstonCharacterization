/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.JacobianImage
public import Foundations.Quasiconformal.Weyl.InverseWeak
public import Foundations.Quasiconformal.Weyl.InverseEnergy

@[expose] public section
open Set Filter Topology MeasureTheory
noncomputable section
namespace Surface
open Beltrami Weyl

theorem Weyl.inverse_weak_bound {D : Set ℂ} {g f : ℂ → ℂ} {k : ℝ}
    (op : IsOpen D) (hg : Admissible D g) (inj : InjOn g D)
    (og : ∀ {s : Set ℂ}, IsOpen s → s ⊆ D → IsOpen (g '' s))
    (cf : ContinuousOn f (g '' D)) (inv : LeftInvOn f g D)
    (nn : ∀ᵐ z : ℂ, z ∈ D → 0 ≤ jac (fderiv ℝ g z))
    (kn : 0 ≤ k) (lt : k < 1) (bd : ∀ᵐ z : ℂ, z ∈ D →
      ‖dbar (fderiv ℝ g z)‖ ≤ k * ‖dz (fderiv ℝ g z)‖) :
    WeakBound k (g '' D) f := by
  have zero : ∀ᵐ z : ℂ, z ∈ D → jac (fderiv ℝ g z) = 0 → fderiv ℝ g z = 0 :=
    bd.mono fun _ h hd => jac_zero lt (h hd)
  have push := jacobian_image op hg inj og nn zero
  have part := inverse_weak op hg inj og cf inv nn zero push
  refine ⟨_,_,⟨?_,invD_local op hg.1 cf inv push kn lt bd (norm_one (α := ℂ)),
    invD_local op hg.1 cf inv push kn lt bd Complex.norm_I,part 1,part Complex.I⟩,?_⟩
  · intro s cp sub
    exact (square_iff ((cf.mono sub).aestronglyMeasurable cp.measurableSet)).mpr
      (((cf.mono sub).norm.pow 2).integrableOn_compact cp)
  · exact (inverse_bound op hg inj og cf inv nn zero push bd).mono
      fun _ h he => invD_bound (h he)

end Surface
end
