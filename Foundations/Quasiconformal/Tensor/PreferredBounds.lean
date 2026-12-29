/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Weyl.SurfaceSign
public import Foundations.Quasiconformal.Rings.DerivativeBound
public import Foundations.Quasiconformal.Weyl.RingRegularity
public import Foundations.Quasiconformal.Tensor.SurfaceEquation

@[expose] public section
open Quasiconformal.Rings Surface Surface.FiniteType
/-! # Uniform dilatation bounds in preferred coordinates -/
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Quasiconformal.Tensor
open Surface.Beltrami Weyl

abbrev scale (d : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ

def bound (k : ℝ) (f : ℂ → ℂ) (z : ℂ) : Prop :=
  DifferentiableAt ℝ f z ∧ ‖dbar (fderiv ℝ f z)‖ ≤ k * ‖dz (fderiv ℝ f z)‖

variable {S X Z : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]

theorem preferred_orientation (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (u : X ≃ₜ Z) (orient : IsOrientationPreservingMarking (b.trans u))
    (x : X) (y : Z) (z : ℂ) (hx : z ∈ (chartAt ℂ x).target)
    (hy : u ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source) :
    SameOrientation z id (chartAt ℂ y ∘ u ∘ (chartAt ℂ x).symm) := by
  let a := chartAt ℂ x
  let d := chartAt ℂ y
  let s := b.symm (a.symm z)
  have p := (marking_iff _).mp pos a (chart_mem_atlas _ _)
  have o := (marking_iff _).mp orient d (chart_mem_atlas _ _)
  have left : b s = a.symm z := b.apply_symm_apply _
  have e := oriented_change (x := s) p o
    ⟨trivial,show b s ∈ a.source by rw [left]; exact a.map_target hx⟩
    ⟨trivial,show u (b s) ∈ d.source by rwa [left]⟩
  change SameOrientation (a (b s)) id (fun w => d (u (b (b.symm (a.symm w))))) at e
  simp only [left,a.right_inv hx,Homeomorph.apply_symm_apply] at e
  exact e

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Z] [IsManifold 𝓘(ℂ) ω Z]

theorem preferred_bounds (b : S ≃ₜ X) (pos : IsOrientationPreservingMarking b)
    (u : X ≃ₜ Z) (orient : IsOrientationPreservingMarking (b.trans u))
    {K : ℝ} (q : RingQC K u) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ (x : X) (y : Z), ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      u ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source →
      bound k (chartAt ℂ y ∘ u ∘ (chartAt ℂ x).symm) z := by
  obtain ⟨k,hk,lt,bd⟩ := uniform_dilatation q.1
  refine ⟨k,hk,lt,?_⟩
  intro x y
  let a := chartAt ℂ x
  let d := chartAt ℂ y
  let V := a.target ∩ (u ∘ a.symm) ⁻¹' d.source
  have op : IsOpen V := (u.continuous.comp_continuousOn a.symm.continuousOn).isOpen_inter_preimage
    a.open_target d.open_source
  have da : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a.symm a.target := (localParam x).hol
  obtain ⟨r,c,i⟩ := q.patch (da.mono (show V ⊆ a.target from inter_subset_left))
    (a.symm.injOn.mono inter_subset_left) y (fun _ h => h.2)
  filter_upwards [(r.admissible op c i).2.1] with z dz hx hy
  have zv : z ∈ V := ⟨hx,hy⟩
  refine ⟨dz zv,bd r op c i z zv (dz zv) ?_⟩
  exact (orientation_jac ((op.eventually_mem zv).mono fun _ h => c.continuousAt
    (op.mem_nhds h))).2 (preferred_orientation b pos u orient x y z hx hy)

end Quasiconformal.Tensor
end
