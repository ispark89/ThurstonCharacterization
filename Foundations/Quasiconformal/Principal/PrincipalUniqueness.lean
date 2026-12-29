/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.CompactMRMT
public import Mathlib.Analysis.Complex.Liouville
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

/-- Principal normalization gives uniqueness even among admissible comparison
maps that have not been assumed injective. -/
theorem principal_unique {μ : Coeff} {R : ℝ} (rp : 0 < R)
    (s : Supported R μ) (small : ‖μ‖ < 1) {f : ℂ → ℂ}
    (ad : Admissible univ f) (norm : Tendsto (fun z => f z - z) (cobounded ℂ) (𝓝 0))
    (eq : ∀ᵐ z : ℂ, dbar (fderiv ℝ f z) = μ z * dz (fderiv ℝ f z)) :
    f = principalAt R μ := by
  obtain ⟨h,c,t,e⟩ := compact_mrmt rp s small
  let g := h.homeomorph (principalAt R μ)
  have fac := (ad.sobolev isOpen_univ).factor isOpen_univ ad.1 (g := g) c g.injective.injOn
    (fun op _ => g.isOpenMap _ op) (w := f ∘ g.symm)
    (fun z _ => by simp) (μ := ⇑μ) (by
      filter_upwards [ae_bound μ,eq,e] with z b a r _
      exact ⟨b.trans_lt small,a,r.2.1⟩)
  have d : Differentiable ℂ (f ∘ g.symm) := by
    intro z
    obtain ⟨w,rfl⟩ := g.surjective z
    exact fac w trivial
  have ti : Tendsto (fun z => f (g.symm z) - z) (cocompact ℂ) (𝓝 0) := by
    have l : Tendsto (fun z => f z - g z) (cobounded ℂ) (𝓝 0) := by
      simpa using! norm.sub t
    rw [Metric.cobounded_eq_cocompact] at l
    exact (l.comp g.symm.toCocompactMap.cocompact_tendsto').congr'
      (Eventually.of_forall fun z => by change f (g.symm z) - g (g.symm z) = _; rw [g.apply_symm_apply])
  have a := (d.sub differentiable_id).eq_const_of_tendsto_cocompact ti
  funext z
  have m : f (g.symm (g z)) - g z = 0 := congrFun a (g z)
  rw [g.symm_apply_apply] at m
  exact sub_eq_zero.mp m

/-- A compact essential support suffices. The witness is the canonical
principal map and is independent of the enclosing disk. -/
theorem measurable_compact_principal (μ : Coeff) (small : ‖μ‖ < 1)
    {S : Set ℂ} (cp : IsCompact S) (sup : ∀ᵐ z : ℂ, z ∉ S → μ z = 0) :
    ∃! F : ℂ → ℂ, IsHomeomorph F ∧ Admissible univ F ∧
      Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0) ∧
      ∀ᵐ z : ℂ, DifferentiableAt ℝ F z ∧
        dbar (fderiv ℝ F z) = μ z * dz (fderiv ℝ F z) ∧
        ‖fderiv ℝ F z‖^2 ≤ ((1+‖μ‖)/(1-‖μ‖)) * jac (fderiv ℝ F z) := by
  obtain ⟨r,hr⟩ := cp.isBounded.subset_ball (0:ℂ)
  have rp : 0 < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
  have s : Supported (max 1 r) μ :=
    sup.mono fun _ h ne => h (fun hz => ne (ball_subset_ball (le_max_right _ _) (hr hz)))
  refine ⟨principalAt (max 1 r) μ,compact_mrmt rp s small,?_⟩
  rintro f ⟨_,ad,t,e⟩
  exact principal_unique rp s small ad t (e.mono fun _ h => h.2.1)

end Quasiconformal.AhlforsBers
end
