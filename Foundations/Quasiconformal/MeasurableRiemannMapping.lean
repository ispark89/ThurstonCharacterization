/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.MRMTDefinitions
public import Foundations.Quasiconformal.Principal.ImageCylinder
public import Foundations.Quasiconformal.Principal.LowerSharp

@[expose] public section
open Surface Thurston Thurston.Sphere Set Filter MeasureTheory Topology
open scoped Thurston.Sphere OnePoint Manifold
noncomputable section
namespace Surface
open SphereQuadratic
open Beltrami

/-- Measurable Riemann mapping theorem on the sphere, with the optimal
ring dilatation and the standard three-point normalization. -/
theorem _root_.Quasiconformal.measurable_riemann_mapping (μ : Coeff) (hμ : ‖μ‖ < 1) :
    ∃ w : SphereMarking Y, Normalized w.val ∧ Equation μ w.val ∧
      IsLeast {K : ℝ | RingQC K w.val} ((1 + ‖μ‖) / (1 - ‖μ‖)) ∧
      ∀ f : Y ≃ₜ Y, Solves μ f → Normalized f → f = w.val := by
  obtain ⟨w,a,_,unique⟩ := Quasiconformal.AhlforsBers.normalized_sphere_mrmt μ hμ
  refine ⟨w,a.1,a.2.1,⟨?_,fun _ q => a.ring_lower hμ q⟩,unique⟩
  obtain ⟨f,b,_⟩ := Quasiconformal.AhlforsBers.global_plane μ hμ
  rw [Quasiconformal.AhlforsBers.normalized_compare hμ b w.val a.1 a.2.2.1 a.2.1]
  exact b.ring_upper hμ

namespace Beltrami
open scoped Classical in
def solutionMap (μ : Coeff) : SphereMarking Y :=
  if h : μ ∈ Metric.ball (0 : Coeff) 1 then
    (Quasiconformal.measurable_riemann_mapping μ (mem_ball_zero_iff.mp h)).choose
  else ⟨Homeomorph.refl _, positiveId⟩
def solution (μ : Disk) : SphereMarking Y := solutionMap μ.val

theorem solution_dilatation (μ : Disk) :
    IsLeast {K : ℝ | RingQC K (solution μ).val} ((1 + ‖μ.val‖) / (1 - ‖μ.val‖)) := by
  rw [solution,solutionMap,dite_eq_left μ.property]
  exact (Quasiconformal.measurable_riemann_mapping μ.val (mem_ball_zero_iff.mp μ.property)).choose_spec.2.2.1

theorem at_center (μ : Coeff) (h : μ ∈ Metric.ball (0 : Coeff) 1) :
    Solves μ (solutionMap μ).val ∧ Normalized (solutionMap μ).val := by
  rw [solutionMap,dite_eq_left h]
  have hs := (Quasiconformal.measurable_riemann_mapping μ (mem_ball_zero_iff.mp h)).choose_spec
  exact ⟨⟨⟨_,hs.2.2.1.1⟩,hs.2.1⟩,hs.1⟩
theorem solves (μ : Disk) : Solves μ.val (solution μ).val := (at_center _ μ.property).1
theorem normalized (μ : Disk) : Normalized (solution μ).val := (at_center _ μ.property).2
end Beltrami
end Surface
end
