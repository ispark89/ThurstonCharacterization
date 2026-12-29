/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.InfinitesimalInput
public import Foundations.Quasiconformal.Tensor.SphereBase
public import Foundations.TeichmullerSpaces.Gardiner.SharpTensor
@[expose] public section
open Set Filter Topology Function Surface Surface.FiniteType Surface.Beltrami
open Thurston Thurston.Sphere Surface.SphereQuadratic
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Teichmuller.Deformation
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

open Quasiconformal.Tensor
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic

/-- The normalized affine coefficient of an optimal representative is a lift
with norm at most the hyperbolic tangent of the distance. -/
theorem sharp_lift (fin : P.Finite) (A : Frame S) (x : TeichmullerSpace S P) :
    letI := metric fin (Or.inl ⟨A.a⟩)
    ∃ μ : Disk, sphereProjection P A μ.val = x ∧
      let K := Real.exp (2 * dist (TeichmullerSpace.mk (A.pos.marked P)) x)
      ‖μ.val‖ ≤ (K - 1) / (K + 1) := by
  let := metric fin (Or.inl ⟨A.a⟩)
  let M := A.pos.marked P
  let : IsManifold 𝓘(ℂ) ω Y := M.analytic
  obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  obtain ⟨u,qc,orient,iso⟩ := (External.teich_extremal fin (Or.inl ⟨A.a⟩) M N _).2 le_rfl
  change Y ≃ₜ N.X at u
  obtain ⟨m,b,hu⟩ := fixed_tensor_sharp A.a A.pos.oriented u orient qc
  let μ := affineDisk m
  let v := (solution μ).val
  have hv : Quasiconformal.Tensor.Solves m v := solves_of_affine (solves μ)
  refine ⟨μ,?_,?_⟩
  · change (fun t : Disk => TeichmullerSpace.mk ((deform ⟨A.a,A.pos⟩ t).property.marked P)) (inDisk μ.val) = TeichmullerSpace.mk N
    rw [show inDisk μ.val = μ from Subtype.ext (inDisk_val μ.property)]
    refine TeichmullerSpace.mk_eq_mk.mpr
      ⟨v.symm.trans u,transition hu hv,transition hv hu,?_⟩
    change SurfaceIsotopicRel ((A.a.trans v).trans (v.symm.trans u)).toContinuousMap
      N.f.toContinuousMap P
    have e : (A.a.trans v).trans (v.symm.trans u) = A.a.trans u := by
      ext1 z
      exact congrArg u (v.symm_apply_apply (A.a z))
    rw [e]
    exact iso
  · change ‖μ.val‖ ≤ (Real.exp (2 * dist (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) - 1) / (Real.exp (2 * dist (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) + 1)
    rw [metric_dist fin (Or.inl ⟨A.a⟩)]
    exact (m.val.norm_coe_le_norm _).trans b

theorem small_lift (fin : P.Finite) (A : Frame S) :
    letI := metric fin (Or.inl ⟨A.a⟩)
    ∀ {r : Coeff → Prop}, (∀ᶠ μ in 𝓝 0, r μ) →
      ∀ᶠ x in 𝓝 (TeichmullerSpace.mk (A.pos.marked P)), ∃ μ, sphereProjection P A μ = x ∧ r μ := by
  let := metric fin (Or.inl ⟨A.a⟩)
  intro r h
  obtain ⟨ε,ep,sub⟩ := Metric.eventually_nhds_iff.mp h
  let o := TeichmullerSpace.mk (A.pos.marked P)
  let K (x : TeichmullerSpace S P) := Real.exp (2 * dist o x)
  have c : ContinuousAt (fun x => (K x - 1) / (K x + 1)) o := by
    unfold K
    fun_prop (disch := positivity)
  have l : (K o - 1)/(K o + 1) < ε := by simpa [K] using ep
  filter_upwards [c.eventually (gt_mem_nhds l)] with x hx
  obtain ⟨μ,e,b⟩ := sharp_lift fin A x
  exact ⟨μ.val,e,sub (mem_ball_zero_iff.mpr (b.trans_lt hx))⟩

end Teichmuller.Deformation
end
