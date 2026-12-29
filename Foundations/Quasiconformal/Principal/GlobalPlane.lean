/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.GlueEquation
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

/-- Analytic solution on the whole plane with the two finite basepoints fixed.
The reciprocal chart is also admissible, including its origin. -/
def NormalPlane (μ : Coeff) (f : ℂ ≃ₜ ℂ) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧ Admissible univ f ∧ PlaneEquation μ f

theorem global_plane (μ : Coeff) (small : ‖μ‖ < 1) :
    ∃ f : ℂ ≃ₜ ℂ, NormalPlane μ f ∧ Admissible univ (fun z : ℂ => (f z⁻¹)⁻¹) := by
  have s : Supported 1 (diskCoeff 1 μ) := by
    filter_upwards [diskForcing_ae ⊤ 1 μ] with z e hz
    exact e.trans (indicator_of_notMem hz _)
  obtain ⟨u,eu,_,fu,iu⟩ := compact_pair zero_lt_one s ((diskCoeff_norm 1 μ).trans_lt small)
  let f := centered u
  have fz : f 0 = 0 := centered_zero _
  obtain ⟨ν,R,rp,sν,b,res⟩ := exterior_coefficient μ f fz
  obtain ⟨g,eg,ag,fg,ig⟩ := compact_pair rp sν (b.trans_lt small)
  let h := f.trans (inverted g)
  have hz : h 0 = 0 := by change inverted g (f 0) = 0; rw [fz,inverted_zero]
  have n : h 1 ≠ 0 := fun e => one_ne_zero (h.injective (e.trans hz.symm))
  let F := h.trans (Homeomorph.mulRight₀ (h 1)⁻¹ (inv_ne_zero n))
  have eq : PlaneEquation μ h :=
    glue_equation μ ν f g fz fu.admissible ag (centered_equation eu) eg res
  have a : Admissible univ F :=
    (fu.trans ig).admissible.comp isOpen_univ (φ := fun z => z * (h 1)⁻¹)
      (contDiff_id.mul contDiff_const)
  refine ⟨F,⟨?_,?_,a,?_⟩,?_⟩
  · change h 0 * (h 1)⁻¹ = 0
    rw [hz,zero_mul]
  · exact mul_inv_cancel₀ n
  · filter_upwards [eq] with z p
    exact equation_post (f := h) (g := fun w => w * (h 1)⁻¹) p
      (differentiableAt_id.mul_const _)
  · have r := (iu.trans fg).admissible.comp isOpen_univ
      (φ := fun w => w * h 1) (contDiff_id.mul contDiff_const)
    have he : (fun z : ℂ => (F z⁻¹)⁻¹) =
        (fun w => w * h 1) ∘ ⇑((inverted u).trans (centered g)) := by
      funext z
      change ((centered g (inverted u z))⁻¹ * (h 1)⁻¹)⁻¹ = centered g (inverted u z) * h 1
      rw [mul_inv,inv_inv,inv_inv]
    rw [he]; exact r

theorem NormalPlane.unique {μ : Coeff} (small : ‖μ‖ < 1) {f g : ℂ ≃ₜ ℂ}
    (a : NormalPlane μ f) (b : NormalPlane μ g) : f = g := by
  let w := g.symm.trans f
  have fac := Surface.Weyl.factor isOpen_univ a.2.2.1 b.2.2.1 g.injective.injOn
    (fun o _ => g.isOpenMap _ o) (w := w)
    (fun z _ => by simp [w]) (μ := ⇑μ) (by
      filter_upwards [ae_bound μ,a.2.2.2,b.2.2.2] with z l e h _
      exact ⟨l.trans_lt small,e.2,h.2⟩)
  have d : Differentiable ℂ w := by
    intro z
    obtain ⟨x,rfl⟩ := g.surjective z
    exact fac x trivial
  have p : Tendsto w (cobounded ℂ) (cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]; exact w.toCocompactMap.cocompact_tendsto'
  obtain ⟨A,B,_,e⟩ := entire_affine_of_proper_injOutside d p isCompact_empty w.injective.injOn
  have v (z) : f z = A * g z + B := by simpa [w] using e (g z)
  have b0 : B = 0 := by simpa [a.1,b.1] using (v 0).symm
  have a1 : A = 1 := by simpa [a.2.1,b.2.1,b0] using (v 1).symm
  exact Homeomorph.ext fun z => by simpa [a1,b0] using v z

theorem plane_sharp {μ : Coeff} (small : ‖μ‖ < 1) {f : ℂ → ℂ}
    (e : PlaneEquation μ f) :
    ∀ᵐ z : ℂ, ‖fderiv ℝ f z‖^2 ≤ ((1+‖μ‖)/(1-‖μ‖)) * jac (fderiv ℝ f z) := by
  filter_upwards [e,ae_bound μ] with z h l
  rw [exact_norm _ _ h.2,jac_eq,h.2,norm_mul,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr small)]
  have le := mul_le_mul_of_nonneg_right l (show 0 ≤ 2*(1+‖μ z‖)*‖dz (fderiv ℝ f z)‖^2 by positivity)
  linarith

end Quasiconformal.AhlforsBers
end
