/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.PeriodRank
@[expose] public section
open Surface Surface.Collar Set Function
open scoped Manifold ContDiff
noncomputable section
namespace Uniformization.Perron

theorem half_plane_picard {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) ω Z] (C : Cover Z) {f : ℂ → Z}
    (d : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x y : ℂ) : f x = f y := by
  obtain ⟨z,hz,e⟩ := C.onto (f 0)
  obtain ⟨g,⟨_,q⟩,_⟩ := C.covering.existsUnique_continuousMap_lifts
    (⟨f,d.continuous⟩ : C(ℂ,Z)) 0 ⟨z,hz⟩ e
  let F : ℂ → ℂ := fun w => (g w).val
  change C.proj ∘ F = f at q
  have op : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_im
  have a := Quasiconformal.Rings.open_cover_holomorphic_lift op
    (T := C.proj) C.covering C.holomorphic isOpen_univ (f := F)
    (continuous_subtypeVal.comp g.continuous).continuousOn (fun w _ => (g w).property)
    (by rw [q]; exact d.mdifferentiableOn)
  have b := mdifferentiable_iff_differentiable.mp (mdifferentiableOn_univ.mp a)
  have k (w) : 0 < (F w).im := (g w).property
  have u := picard_two b zero_ne_one
    (fun w h => by have := k w; simp [h] at this)
    (fun w h => by have := k w; simp [h] at this) x y
  rw [← q, comp_apply, comp_apply, u]

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.analytic MarkedRiemannSurface.hausdorff
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S] {P : Set S}

omit [CompactSpace S] in
theorem plane_of_entire_curve (M : MarkedRiemannSurface S P) {g : ℕ} (pos : 0 < g)
    (gen : HasTopologicalGenus S g) {f : ℂ → M.X}
    (d : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {x y : ℂ} (ne : f x ≠ f y) :
    PlaneCovered M.X :=
  (positive_genus_models M pos gen).resolve_right fun ⟨C⟩ => ne (half_plane_picard C d x y)
end Uniformization.Perron
