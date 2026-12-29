/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.RelativeSurface
public import Foundations.TeichmullerSpaces.Gardiner.FiniteTypeEquicontinuity
public import Foundations.TeichmullerSpaces.InfimumMetric

@[expose] public section
open Surface Surface.FiniteType Teichmuller.Extremal Quasiconformal.Tensor
open Quasiconformal.Rings Set Filter MeasureTheory Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N : MarkedRiemannSurface S P}

/-- Relative composition preserves the marking and satisfies the exact
uniform norm estimate for every pointwise source bound simultaneously.
This discharges Gardiner's general relative control hypothesis. -/
theorem relativeControl (a : MarkedSolution M N) : RelativeControl a := by
  intro u
  let g := u.h.symm.trans a.h
  have qc := (u.solves.ring.inverse M.f M.orientation u.orient).trans a.solves.ring
  have e : SurfaceIsotopicRel (M.f.trans g).toContinuousMap (M.f.trans a.h).toContinuousMap P :=
    ((inverse_marking M M u.h u.orient u.iso).2.postcomp a.h)
  have iso := e.trans a.iso
  have pos := Teichmuller.Hubbard.orientation_of_isotopic iso N.orientation
  obtain ⟨k,kn,kl,bd⟩ := preferred_bounds M.f M.orientation g pos qc
  obtain ⟨v,vs,ctrl⟩ := optimal_tensor_of_preferred_bounds qc kn kl bd
  refine ⟨⟨g,pos,iso,v,vs⟩,rfl,fun r rn br => ?_⟩
  exact ctrl r rn (relative_preferred_bounds u.solves a.solves qc br)

/-- The norm minimum is a geometric dilatation minimum; no assumption
of the Teichmüller theorem or of sharpness of a particular stretch. -/
theorem MarkedSolution.isLeast_dilatation (a : MarkedSolution M N) (opt : a.Extremal) :
    IsLeast {J : ℝ | RepresentsQC M N J} ((1+‖a.μ.val‖)/(1-‖a.μ.val‖)) := by
  refine ⟨a.represents,?_⟩
  rintro J ⟨h,q,o,i⟩
  obtain ⟨μ,bd,sol⟩ := fixed_tensor_sharp M.f M.orientation h o q
  have low := opt ⟨h,o,i,μ,sol⟩
  have j : 0 < J+1 := by linarith [q.1]
  have ineq := (le_div_iff₀ j).mp (low.trans bd)
  apply (div_le_iff₀ (sub_pos.mpr a.μ.property.2)).mpr
  nlinarith

theorem MarkedSolution.inf_is_min (a : MarkedSolution M N) (opt : a.Extremal) :
    IsLeast {J : ℝ | RepresentsQC M N J} (qcInf M N) :=
  qcInf_isLeast_of_minimum a.represents (fun _ h => (a.isLeast_dilatation opt).2 h)

variable [CompactSpace S]
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q]

/-- Gardiner's existence reduction for all negative finite types.
Only the remaining local topological input, the initial QC
representative, and the intrinsic cotangent/integration inputs remain.
The normal family, sharp limits and relative composition are theorems. -/
theorem existence_of_negative (fin : P.Finite) (neg : Negative S P)
    (H : Surface.Isotopy.IdentityIsotopyNeighborhood S P)
    {K : ℝ} (ex : RepresentsQC M N K)
    (D : Pairing (tensors M.X) Q)
    (triv : TrivialDirections D) (eq : CotangentEquality D) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  obtain ⟨a,opt⟩ := minimum_solution_of_negative fin neg H ex
  exact existence_of_minimum D a opt triv (relativeControl a) eq

/-- Infimum attainment before the identification of the minimizing map
as a Teichmüller map. The infimum distance is defined independently. -/
theorem inf_is_min_of_negative (fin : P.Finite) (neg : Negative S P)
    (H : Surface.Isotopy.IdentityIsotopyNeighborhood S P)
    {K : ℝ} (ex : RepresentsQC M N K) :
    IsLeast {J : ℝ | RepresentsQC M N J} (qcInf M N) := by
  obtain ⟨a,opt⟩ := minimum_solution_of_negative fin neg H ex
  exact a.inf_is_min opt

end Teichmuller.Gardiner
end
