/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Principal.GlobalPlane
public import Foundations.SurfaceTopology.Orientation
public import Foundations.Quasiconformal.Weyl.JacobianSign
@[expose] public section
open MeasureTheory Set Filter Topology Complex Metric Bornology Function
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace Quasiconformal.AhlforsBers
open Surface.Weyl Surface.Beltrami

open Surface Thurston Thurston.Sphere
open scoped Thurston.Sphere OnePoint

theorem NormalPlane.positive {μ : Coeff} (small : ‖μ‖ < 1) {f : ℂ ≃ₜ ℂ}
    (a : NormalPlane μ f) (z : ℂ) : SameOrientation z id f := by
  have ex : ∃ x, 0 < jac (fderiv ℝ f x) := by
    by_contra! neg
    have zero : ∀ᵐ x : ℂ, fderiv ℝ f x = 0 := by
      filter_upwards [ae_bound μ,a.2.2.2] with x h e
      have c := jac_control (h.trans_lt small) e.2
      exact c.2 (le_antisymm (neg x) c.1)
    have hol := hol_off a.2.2.1 isOpen_univ (zero.mono fun x h _ => by rw [h]; simp [dbar])
    obtain ⟨x,hx⟩ := zero.exists
    have an := hol.analyticAt (Filter.univ_mem (f := 𝓝 x))
    have dn := SphereQuadratic.derivative_of_injective an Filter.univ_mem f.injective.injOn
    have d : HasFDerivAt f (Slope (deriv f x)) x :=
      an.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have e := (slope_parts (deriv f x)).1
    rw [← d.fderiv,hx] at e
    exact dn (by simpa [dz] using e.symm)
  obtain ⟨x,hx⟩ := ex
  have ox : SameOrientation x id f :=
    (orientation_jac (f := ⇑f) (Eventually.of_forall fun _ => f.continuous.continuousAt)).1 hx
  have cmp : SameOrientation x id f ↔ SameOrientation z id f :=
    isPreconnected_univ.induction₂ (fun u v => SameOrientation u id f ↔ SameOrientation v id f)
      (fun _ hu => (orientation_local isOpen_univ f.continuous.continuousOn f.injective.injOn
        (fun o _ => f.isOpenMap _ o) hu).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (mem_univ _) (mem_univ _)
  exact cmp.mp ox

theorem NormalPlane.marking {μ : Coeff} (small : ‖μ‖ < 1) {f : ℂ ≃ₜ ℂ}
    (a : NormalPlane μ f) : PositiveMarking f.onePointCongr := by
  change OrientedChart (f.onePointCongr.toOpenPartialHomeomorph.trans south)
  apply (orientedChart_iff _).mpr
  intro k hk x hx h
  have sx : x ∈ south.source := by
    rw [south_source]
    intro e
    have u := h.2
    change f.onePointCongr x ∈ south.source at u
    rw [south_source,e] at u
    exact u rfl
  apply ((orientedChart_iff south).mp (oriented (show south ∈ atlas ℂ Y from Or.inl rfl))
    k hk x hx sx).trans
  apply ((a.positive small (south x)).chart south sx rfl).congr .rfl
  filter_upwards [south.open_source.eventually_mem sx] with y hy
  rw [south_source] at hy
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy
  change f (south ↑z) = south ((f z : ℂ) : Y)
  rw [south_coe,south_coe]

end Quasiconformal.AhlforsBers
end
