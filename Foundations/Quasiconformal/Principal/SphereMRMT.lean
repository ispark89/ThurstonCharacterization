/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.AffineLocus
public import Foundations.Quasiconformal.Principal.NorthEquation
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

open Surface Thurston Thurston.Sphere
open scoped Thurston.Sphere OnePoint

def restrictSphere (u : Y ≃ₜ Y) (hu : u ∞ = ∞) : ℂ ≃ₜ ℂ :=
  let hi := show u.symm ∞ = ∞ from u.symm_apply_eq.mpr hu.symm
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

theorem affine_extension (f : ℂ ≃ₜ ℂ) : affine f.onePointCongr = ⇑f := by
  funext z
  exact south_coe (f z)

theorem normalized_compare {μ : Coeff} (small : ‖μ‖ < 1) {f : ℂ ≃ₜ ℂ}
    (a : NormalPlane μ f) (w : Y ≃ₜ Y) (n : Normalized w)
    (ad : Admissible univ (affine w)) (e : Equation μ w) : w = f.onePointCongr := by
  let g := restrictSphere w n.2.2
  have b : NormalPlane μ g := by
    refine ⟨?_,?_,ad,e⟩
    · change south (w ↑(0:ℂ)) = 0
      rw [n.1,south_coe]
    · change south (w ↑(1:ℂ)) = 1
      rw [n.2.1,south_coe]
  have eq := b.unique small a
  apply Homeomorph.ext
  intro z
  induction z using OnePoint.rec with
  | infty => exact n.2.2
  | coe z =>
    change w ↑z = ((f z : ℂ) : Y)
    rw [← eq]
    exact (south.left_inv (finite_image n.2.2 z)).symm

/-- The analytic, two-chart conclusion of normalized MRMT. -/
def SphereAnalytic (μ : Coeff) (w : Y ≃ₜ Y) : Prop :=
  Normalized w ∧ Equation μ w ∧
  Admissible univ (affine w) ∧ Admissible univ (northMap w) ∧
  (∀ᵐ z : ℂ, ‖fderiv ℝ (affine w) z‖^2 ≤
    ((1+‖μ‖)/(1-‖μ‖)) * jac (fderiv ℝ (affine w) z)) ∧
  ∀ᵐ z : ℂ, DifferentiableAt ℝ (northMap w) z ∧
    dbar (fderiv ℝ (northMap w) z) = northCoeff μ z * dz (fderiv ℝ (northMap w) z) ∧
    ‖fderiv ℝ (northMap w) z‖^2 ≤ ((1+‖μ‖)/(1-‖μ‖)) * jac (fderiv ℝ (northMap w) z)

/-- All coefficients in the open unit ball, without support assumptions.
Uniqueness also applies to the geometric comparison class of the original axiom. -/
theorem normalized_sphere_mrmt (μ : Coeff) (small : ‖μ‖ < 1) :
    ∃ w : SphereMarking Y, SphereAnalytic μ w.val ∧
      (∀ v : Y ≃ₜ Y, Normalized v → Admissible univ (affine v) → Equation μ v → v = w.val) ∧
      ∀ v : Y ≃ₜ Y, Solves μ v → Normalized v → v = w.val := by
  obtain ⟨f,a,b⟩ := global_plane μ small
  refine ⟨⟨f.onePointCongr,a.marking small⟩,?_,normalized_compare small a,?_⟩
  · change SphereAnalytic μ f.onePointCongr
    have n : Normalized f.onePointCongr :=
      ⟨congrArg (OnePoint.some : ℂ → Y) a.1,congrArg (OnePoint.some : ℂ → Y) a.2.1,rfl⟩
    refine ⟨n,?_,?_,?_,?_,north_equation small a⟩
    · unfold Equation; rw [affine_extension]; exact a.2.2.2
    · rw [affine_extension]; exact a.2.2.1
    · rw [northMap_extend f a.1]; exact b
    · rw [affine_extension]; exact plane_sharp small a.2.2.2
  intro v sol n
  obtain ⟨K,q⟩ := sol.1
  have ad := finite_admissible v q
  have u : finitePlane v = univ := by
    apply eq_univ_of_forall
    intro z
    exact fun e => OnePoint.coe_ne_infty _ (v.injective (e.trans n.2.2.symm))
  rw [u] at ad
  exact normalized_compare small a v n ad sol.2

theorem unique_sphere_analytic (μ : Coeff) (small : ‖μ‖ < 1) :
    ∃! w : SphereMarking Y, SphereAnalytic μ w.val := by
  obtain ⟨w,a,c,_⟩ := normalized_sphere_mrmt μ small
  exact ⟨w,a,fun v h => Subtype.ext (c v.val h.1 h.2.2.1 h.2.1)⟩

end Quasiconformal.AhlforsBers
end
