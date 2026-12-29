/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.PlaneSolution
public import Foundations.Quasiconformal.Rings.RingPatch
@[expose] public section
open Quasiconformal.Rings

/-! # The plane solution on univalent patches -/
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere OnePoint ComplexConjugate
noncomputable section
namespace Surface.Beltrami

theorem plane_patch (ν : Disk) {D : Set ℂ} {h : ℂ → ℂ}
    (hol : DifferentiableOn ℂ h D) (inj : InjOn h D) :
    ∃ K, Quasiconformal.Rings.RingOn K D (planeSolution ν ∘ h) ∧ ContinuousOn (planeSolution ν ∘ h) D ∧
      InjOn (planeSolution ν ∘ h) D := by
  let p := south.symm ∘ h
  have ds : OpenPartialHomeomorph.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) south := by
    rw [← chart_coe 0]
    exact mdifferentiable_chart _
  have dh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D := by
    apply ds.2.comp (mdifferentiableOn_iff_differentiableOn.mpr hol)
    intro z _
    have e := south.map_source (show (↑(h z) : Y) ∈ south.source by
      rw [south_source]; exact OnePoint.coe_ne_infty _)
    rwa [south_coe] at e
  have ip : InjOn p D := fun _ hx _ hy e => inj hx hy (OnePoint.coe_injective e)
  obtain ⟨K,q⟩ := (solves ν).1
  have chk := q.toFT.patch dh ip ((0 : ℂ) : Y)
  rw [chart_coe] at chk
  exact ⟨K,chk (fun z _ => finite_image (normalized ν).2.2 (h z))⟩

end Surface.Beltrami
end
