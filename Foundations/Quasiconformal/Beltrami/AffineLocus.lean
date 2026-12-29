/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.MRMTDefinitions
public import Foundations.Quasiconformal.Weyl.RingRegularity

@[expose] public section
/-! # The normalized Ahlfors–Bers solution in the affine plane -/

open Thurston Thurston.Sphere Set Filter Topology
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Beltrami

theorem finite_image {u : Y ≃ₜ Y} (hu : u ∞ = ∞) (z : ℂ) : u ↑z ∈ south.source := by
  rw [south_source]
  exact fun e => OnePoint.coe_ne_infty z (u.injective (e.trans hu.symm))

theorem affine_continuous {u : Y ≃ₜ Y} (hu : u ∞ = ∞) : Continuous (affine u) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (south.continuousAt (finite_image hu z)).comp (f := u ∘ (OnePoint.some : ℂ → Y))
    (u.continuous.comp OnePoint.continuous_coe).continuousAt

def finitePlane (g : Y ≃ₜ Y) := {z : ℂ | g ↑z ≠ ∞}

theorem finite_open (g : Y ≃ₜ Y) : IsOpen (finitePlane g) :=
  isClosed_singleton.isOpen_compl.preimage (g.continuous.comp OnePoint.continuous_coe)

theorem affine_admissible (g : Y ≃ₜ Y) {K : ℝ} (qg : SphereQuadratic.RingQC K g)
    {D : Set ℂ} (op : IsOpen D) (fin : ∀ z ∈ D, g ↑z ∈ south.source) :
    Weyl.Admissible D (affine g) := by
  have ds : OpenPartialHomeomorph.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) south := by
    rw [← chart_coe 0]
    exact mdifferentiable_chart _
  have dh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) south.symm D := by
    apply ds.2.mono
    intro z _
    have e := south.map_source (show (↑z : Y) ∈ south.source by
      rw [south_source]; exact OnePoint.coe_ne_infty _)
    rwa [south_coe] at e
  have chk := qg.toFT.patch dh OnePoint.coe_injective.injOn ((0 : ℂ) : Y)
  rw [chart_coe] at chk
  obtain ⟨q,c,i⟩ := chk fin
  exact q.admissible op c i

theorem finite_admissible (g : Y ≃ₜ Y) {K : ℝ} (qg : SphereQuadratic.RingQC K g) :
    Weyl.Admissible (finitePlane g) (affine g) := by
  apply affine_admissible g qg (finite_open g)
  intro z hz
  rw [south_source]
  exact hz

end Surface.Beltrami
end
