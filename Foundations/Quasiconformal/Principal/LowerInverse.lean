/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.SphereMRMT
public import Foundations.Quasiconformal.Weyl.InverseWeakBound
public import Foundations.Quasiconformal.Weyl.SobolevStokes
public import Foundations.Quasiconformal.Weyl.WeakCoefficient
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

/-- The weak inverse solves a bounded Beltrami equation. Straightening by the
analytic existence theorem identifies it with a normalized strong solution. -/
theorem NormalPlane.inverse {μ : Coeff} (small : ‖μ‖ < 1) {g : ℂ ≃ₜ ℂ}
    (a : NormalPlane μ g) : ∃ ν : Coeff, ‖ν‖ ≤ ‖μ‖ ∧ NormalPlane ν g.symm := by
  have nn : ∀ᵐ z : ℂ, z ∈ (univ : Set ℂ) → 0 ≤ jac (fderiv ℝ g z) :=
    ((ae_bound μ).and a.2.2.2).mono fun _ h _ => (jac_control (h.1.trans_lt small) h.2.2).1
  have weak := inverse_weak_bound isOpen_univ a.2.2.1 g.injective.injOn
    (fun o _ => g.isOpenMap _ o) g.symm.continuous.continuousOn
    (fun z _ => g.symm_apply_apply z) nn (norm_nonneg μ) small (by
      filter_upwards [ae_bound μ,a.2.2.2] with z b e _
      rw [e.2,norm_mul]; exact mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rw [image_univ,g.surjective.range_eq] at weak
  obtain ⟨X,Z,so,bd⟩ := weak
  obtain ⟨ν,b,eq⟩ := so.coefficient isOpen_univ (norm_nonneg μ) small bd
  obtain ⟨f,c,_⟩ := global_plane ν.val (b.trans_lt small)
  let w := f.symm.trans g.symm
  have fac := so.factor isOpen_univ g.symm.continuous.continuousOn c.2.2.1 f.injective.injOn
    (fun o _ => f.isOpenMap _ o) (w := w) (fun z _ => by simp [w]) (μ := ⇑ν.val) (by
      filter_upwards [ae_bound ν.val,eq,c.2.2.2] with z l e h _
      exact ⟨l.trans_lt (b.trans_lt small),e trivial,h.2⟩)
  have d : Differentiable ℂ w := by
    intro z
    obtain ⟨x,rfl⟩ := f.surjective z
    exact fac x trivial
  have p : Tendsto w (cobounded ℂ) (cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]; exact w.toCocompactMap.cocompact_tendsto'
  obtain ⟨A,B,_,e⟩ := entire_affine_of_proper_injOutside d p isCompact_empty w.injective.injOn
  have v (z) : g.symm z = A * f z + B := by simpa [w] using e (f z)
  have g0 : g.symm 0 = 0 := g.symm_apply_eq.mpr a.1.symm
  have g1 : g.symm 1 = 1 := g.symm_apply_eq.mpr a.2.1.symm
  have b0 : B = 0 := by simpa [g0,c.1] using (v 0).symm
  have a1 : A = 1 := by simpa [g1,c.2.1,b0] using (v 1).symm
  have he : g.symm = f := Homeomorph.ext fun z => by simpa [a1,b0] using v z
  exact ⟨ν.val,b,he.symm ▸ c⟩

end Quasiconformal.AhlforsBers
end
