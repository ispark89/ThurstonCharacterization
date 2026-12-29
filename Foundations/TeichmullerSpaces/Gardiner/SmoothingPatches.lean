/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothGerms
public import Foundations.TeichmullerSpaces.Gardiner.TransplantControl

@[expose] public section
open Set Filter Topology Metric Surface Surface.Isotopy Surface.FiniteType Thurston
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Gardiner

/-! # Localizing the unmarked smoothing problem

The two charts in a patch are fixed before any replacement is made.
Only the map between them varies. -/

/-- A purely planar local approximation property. Here C is the compact
part on which the change of coordinates was already regular, and the
smaller concentric disk is the new region to regularize. -/
def PlanarDiskSmoothing : Prop :=
  ∀ (e : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) (r : ℝ), 0 < r →
    closedBall z r ⊆ e.source →
    (∀ w ∈ closedBall z r, SameOrientation w id e) →
    ∀ C : Set ℂ, IsCompact C → C ⊆ closedBall z r →
      (∀ w ∈ C, ChartPositive e w) →
      ∀ V ∈ 𝓝 (Homeomorph.refl ℂ).toContinuousMap,
        ∃ f : ℂ ≃ₜ ℂ, f.toContinuousMap ∈ V ∧ (∀ w ∉ closedBall z r, f w = w) ∧
          ∀ w ∈ closedBall z (r/2) ∪ C, ChartPositive (e ∘ f) w

section
variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z]

structure RoundPatch (u : X ≃ₜ Z) (x : X) where
  r : ℝ
  pos : 0 < r
  inside : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target
  partner : MapsTo u ((chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) r)
    (chartAt ℂ (u x)).source

namespace RoundPatch
variable {u : X ≃ₜ Z} {x : X}

theorem exists_at (u : X ≃ₜ Z) (x : X) : Nonempty (RoundPatch u x) := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (u x)
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : u (a.symm (a x)) ∈ b.source := by rw [a.left_inv ax]; exact mem_chart_source _ _
  have nn : a.target ∩ a.symm ⁻¹' (u ⁻¹' b.source) ∈ 𝓝 (a x) :=
    inter_mem (a.open_target.mem_nhds (a.map_source ax))
      ((a.continuousAt_symm (a.map_source ax)).preimage_mem_nhds
        ((b.open_source.preimage u.continuous).mem_nhds bx))
  obtain ⟨r,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nn
  refine ⟨⟨r,rp,fun z hz => (sub hz).1,?_⟩⟩
  rintro _ ⟨w,hw,rfl⟩
  exact (sub hw).2

variable (D : RoundPatch u x)
def outer := (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) D.r
def core := (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) (D.r/2)

theorem compact_outer : IsCompact D.outer :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ x).symm.continuousOn.mono D.inside)

theorem compact_core : IsCompact D.core :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ x).symm.continuousOn.mono
      ((closedBall_subset_closedBall (half_le_self D.pos.le)).trans D.inside))

theorem center : x ∈ interior D.core := by
  let a := chartAt ℂ x
  have hx : x ∈ a.source := mem_chart_source _ _
  have hsub : ball (a x) (D.r/2) ⊆ a.target :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall
      (half_le_self D.pos.le)).trans D.inside)
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((a.symm.isOpen_image_of_subset_source isOpen_ball hsub).mem_nhds
      ⟨a x,mem_ball_self (half_pos D.pos),a.left_inv hx⟩)
    (image_mono ball_subset_closedBall))

theorem in_core : D.core ⊆ D.outer :=
  image_mono (closedBall_subset_closedBall (half_le_self D.pos.le))

theorem chart_outer {y : X} (hy : y ∈ D.outer) :
    y ∈ (chartAt ℂ x).source ∧ chartAt ℂ x y ∈ closedBall (chartAt ℂ x x) D.r := by
  obtain ⟨w,hw,rfl⟩ := hy
  exact ⟨(chartAt ℂ x).map_target (D.inside hw),by rwa [(chartAt ℂ x).right_inv (D.inside hw)]⟩

theorem chart_core {y : X} (hy : y ∈ D.core) :
    chartAt ℂ x y ∈ closedBall (chartAt ℂ x x) (D.r/2) := by
  obtain ⟨w,hw,rfl⟩ := hy
  rwa [(chartAt ℂ x).right_inv (D.inside (closedBall_subset_closedBall (half_le_self D.pos.le) hw))]

end RoundPatch
end
end Teichmuller.Gardiner
end
