/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.SmoothRepresentative
public import Foundations.TeichmullerSpaces.Gardiner.FiberIntegration
public import Foundations.TeichmullerSpaces.Gardiner.PackedPairing
public import Foundations.TeichmullerSpaces.Gardiner.SphereLimitBridge

@[expose] public section
open Surface Surface.FiniteType Surface.Disk Surface.Isotopy
open Set Filter Topology Function Quasiconformal.Tensor
open scoped Manifold
noncomputable section
namespace Teichmuller.Gardiner

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {M N : MarkedRiemannSurface S P}

/-- Combine the analytic QC criterion and the Banach-fiber integration
with the previously proved relative compactness. The stated inputs
are topological smoothing, a local strict submersion and the geometric
cotangent equality. No global Teichmüller theorem is used. -/
theorem existence_of_smooth_submersion {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (fin : P.Finite) (neg : Negative S P)
    (u : M.X ≃ₜ N.X) (c : PositiveC1 u)
    (iso : SurfaceIsotopicRel (M.f.trans u).toContinuousMap N.f.toContinuousMap P)
    (D : Pairing (tensors M.X) Q) {F : tensors M.X → E}
    {L : tensors M.X →L[ℝ] E}
    (d : HasStrictFDerivAt F L 0) (onto : Surjective L)
    (ker : ∀ η : tensors M.X, D.eval η = 0 → L η = 0)
    (fiber : ∀ᶠ η in 𝓝 (0 : tensors M.X), F η = F 0 →
      ∃ R : MarkedRiemannSurface S P,
        Solves (asBall η) (M.f.symm.trans R.f) ∧ TeichEquivalent R M)
    (eq : CotangentEquality D) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  obtain ⟨K,ex⟩ := initial_qc_of_positiveC1 u c iso
  exact existence_of_negative_finite_type fin neg ex D
    (trivialDirections_of_deformation_submersion D d onto ker fiber) eq

open Thurston Thurston.Sphere Surface.Beltrami Surface.SphereQuadratic
open scoped Thurston.Sphere OnePoint

/-- The normalized sphere fiber problem has no remaining isotopy,
analytic stability, variation, or cotangent hypothesis. The reference
Beltrami solution specifies an already nonempty class. -/
theorem sphere_existence_normalized {P : Set Y} (hp : P.Finite)
    (hi : ∞ ∈ P) (h0 : (0:ℂ) ∈ nodes hp) (h1 : (1:ℂ) ∈ nodes hp)
    (ref : Disk) :
    ∃ μ ∈ SphereMarkedFiber P ref, SphereMarkedMinimum P μ ∧
      (μ.val = 0 ∨ ∃ q : Q P, area q = 1 ∧
        ∀ᵐ z : ℂ, μ.val z = (‖μ.val‖:ℂ) * phase (coeff q z)) := by
  have H : IdentityIsotopyNeighborhood Y P := by
    obtain ⟨D,cv,ov,mark⟩ := marked_sphere_cell_decomposition_with_incidence hp
      ⟨Homeomorph.refl Y⟩
    obtain ⟨G,hG,gs⟩ := (mark false).2
    exact identity_isotopy_neighborhood_of_narrow_boundaries D cv ov
      (fun i y hy => Or.inl ((mark i).1 hy)) hp G (inter_subset_left.trans hG) gs
      (fun L B O a _ _ bm mid => narrowBoundaryPartitions_of_mid L B O a bm mid)
  exact sphere_existence_of_identity_neighborhood hp hi h0 h1 ref H

end Teichmuller.Gardiner
end
