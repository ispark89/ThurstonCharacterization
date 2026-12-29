/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.TentContinuity

@[expose] public section
open Surface Surface.FiniteType
/-! # From small ring distortion to continuity of the marked projection -/
open Surface Thurston Thurston.Sphere Set Filter Topology
open scoped Manifold Thurston.Sphere
noncomputable section
namespace Teichmuller.Deformation
open SphereQuadratic Surface.Beltrami

/-- It suffices that the distortion tends to one. No sharp constant is needed. -/
def SmallDistortion : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ μ : Coeff in 𝓝 0, Surface.FiniteType.RingQC (1+ε) (solution (inDisk μ)).val

theorem small_of_dilatation
    (h : ∀ μ : Disk, Surface.FiniteType.RingQC ((1 + ‖μ.val‖)/(1 - ‖μ.val‖)) (solution μ).val) :
    SmallDistortion := by
  intro ε he
  have ct : ContinuousAt (fun μ : Coeff => (1 + ‖μ‖)/(1 - ‖μ‖)) 0 := by
    fun_prop (disch := norm_num)
  have near := ct.eventually (gt_mem_nhds
    (show (1 + ‖(0:Coeff)‖)/(1 - ‖(0:Coeff)‖) < 1 + ε by simpa using he))
  filter_upwards [near,Metric.ball_mem_nhds (0:Coeff) one_pos] with μ hm hμ
  apply (h (inDisk μ)).mono
  rw [inDisk_val hμ]
  exact hm.le

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

theorem projection_of_small_distortion (fin : P.Finite) (h : SmallDistortion) (A : Frame S) :
    letI := metric fin (Or.inl ⟨A.a⟩)
    ContinuousAt (sphereProjection P A) 0 := by
  let := metric fin (Or.inl ⟨A.a⟩)
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  have pos : 0 < Real.exp (ε) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr he)
  filter_upwards [h _ pos] with μ hm
  let B := deform ⟨A.a,A.pos⟩ (inDisk μ)
  have iso : SurfaceIsotopicRel
      (A.a.trans (solution (inDisk μ)).val).toContinuousMap B.val.toContinuousMap P :=
    ⟨ContinuousMap.HomotopyRel.refl _ P, fun _ => B.val.isHomeomorph⟩
  rw [dist_comm,sphere_origin,metric_dist fin (Or.inl ⟨A.a⟩)]
  have le := (External.finite_extremal fin (Or.inl ⟨A.a⟩) (A.pos.marked P) (B.property.marked P)).1 _
    (solution (inDisk μ)).val hm iso
  change Real.exp (2 * distance _ (sphereProjection P A μ)) ≤ _ at le
  rw [show 1 + (Real.exp ε - 1) = Real.exp ε by ring] at le
  have e := Real.exp_le_exp.mp le
  linarith

end Teichmuller.Deformation
end
