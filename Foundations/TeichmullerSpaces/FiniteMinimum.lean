/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.PolarSharpness
public import Foundations.Quasiconformal.Tensor.SurfaceTensors

@[expose] public section
open Teichmuller.Extremal
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Surface
open FiniteType Quasiconformal.Tensor
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N : MarkedRiemannSurface S P} {K : ℝ}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

namespace FiniteType
variable [CompactSpace S]

/-- Conditional equality of the marked QC infimum, the cylinder formula and a minimum
in the full Beltrami fiber, for any choice of the integration operator.
The argument also covers the diagonal and the unmarked torus. -/
theorem finite_fiber_minimum [HasStraightening S] (fin : P.Finite) (N M : MarkedRiemannSurface S P)
    (I : Integration (N.remark ∅)) (A : PolarParametrization N I)
    (realize : Teichmuller.Foliations.MF.Realization (N.f '' P) (Teichmuller.Foliations.MF.space (N.f '' P))) :
    let K := Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N))
    qcInf M N = K ∧ RepresentsQC M N K ∧ HeightWitness M N K ∧
    IsLeast {r : ℝ | ∃ μ : Ball N.X, projection I P μ = TeichmullerSpace.mk M ∧
      r = ‖μ.val‖} ((K-1)/(K+1)) := by
  dsimp only
  by_cases e : TeichEquivalent M N
  · have f := represents_of_equivalent e
    have kv := extremal_of_equivalent e
    obtain ⟨g,h,_,iso⟩ := f
    have eq := le_antisymm (kv.1 1 g h iso) kv.2.1.one_le
    rw [eq,sub_self,zero_div]
    have r := represents_of_equivalent e
    refine ⟨le_antisymm r.inf_le r.one_le_inf,r,fun k hk hlt => (not_lt.mpr hk hlt).elim,?_,?_⟩
    · let μ : Ball N.X := ⟨0,(tensors N.X).zero_mem,by simp⟩
      have z : ‖μ.val‖ = 0 := norm_zero
      have v : RepresentsQC N (polarEnd N I μ) 1 := by
        have rep := representative_of_fiber (N := N) (M := polarEnd N I μ) (μ := μ) I rfl
        simpa only [z,add_zero,sub_zero,div_one] using rep
      have point := TeichmullerSpace.mk_eq_mk.mpr v.rigid
      exact ⟨μ,point.symm.trans (TeichmullerSpace.mk_eq_mk.mpr e.symm),z.symm⟩
    · rintro _ ⟨ν,_,rfl⟩
      exact norm_nonneg _
  obtain ⟨K,μ,mem,bd,r,w,eq⟩ := A.sharp realize fin e
  rw [eq]
  have inf : qcInf M N = K := by
    refine le_antisymm r.inf_le (le_csInf ⟨_,r⟩ ?_)
    rintro J ⟨g,qc,_,iso⟩
    exact eq.ge.trans (HeightTransfer.lower (A.transfer fin e M N) J g qc iso)
  have low (ν : Ball N.X) (hv : projection I P ν = TeichmullerSpace.mk M) :
      (K-1)/(K+1) ≤ ‖ν.val‖ := by
    rw [← inf]
    exact fiber_norm_lower (N := N) I hv
  refine ⟨inf,r,w,⟨μ,mem,le_antisymm (low μ mem) bd⟩,?_⟩
  rintro _ ⟨ν,hv,rfl⟩
  exact low ν hv

end FiniteType
end Surface
end
