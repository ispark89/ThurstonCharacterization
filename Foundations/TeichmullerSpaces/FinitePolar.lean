/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.ConditionalRealization
public import Foundations.Quasiconformal.Tensor.DirectionAE
public import Foundations.TeichmullerSpaces.Deformation.FiberMinimum
open Teichmuller.Foliations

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

/-- The representative given by integration on the compactification. -/
def polarEnd (N : MarkedRiemannSurface S P) (I : Integration (N.remark ∅))
    (μ : Ball N.X) : MarkedRiemannSurface S P := (I.deform μ).remark P

/-- A hypothesis for the optional approximation argument.
The dimension clause includes the unmarked torus separately. Continuity
is at fixed radial parameter, locally uniformly in the differential on
the complement of the marks. QC neighborhoods are used so that the
height metric need not yet be known to be a metric. -/
structure PolarParametrization (N : MarkedRiemannSurface S P)
    (I : Integration (N.remark ∅)) : Prop where
  type_of_distinct : ∀ M : MarkedRiemannSurface S P, ¬ TeichEquivalent M N →
    ∃ g : ℕ, HasTopologicalGenus S g ∧ (3 < 3*g + P.ncard ∨ g = 1)
  onto : ∀ M : MarkedRiemannSurface S P, ¬ TeichEquivalent M N →
    ∃ (q : QuadraticDifferential (N.f '' P)) (K : ℝ) (μ : Ball N.X),
      (∃ z, z ∉ q.zeroLocus) ∧ 1 < K ∧ TensorOf q ((K-1)/(K+1)) μ ∧
      projection I P μ = TeichmullerSpace.mk M
  continuous : ∀ {T : Type} [TopologicalSpace T] (F : T → QuadraticDifferential (N.f '' P)),
    MF.CompactConvergence F → ∀ (x : T), (∃ z, z ∉ (F x).zeroLocus) →
    ∀ (K : ℝ), 1 < K → ∀ μ : Ball N.X, TensorOf (F x) ((K-1)/(K+1)) μ →
    ∀ t : ℝ, 1 < t → ∀ᶠ y in 𝓝 x, ∀ ν : Ball N.X,
      TensorOf (F y) ((K-1)/(K+1)) ν → RepresentsQC (polarEnd N I μ) (polarEnd N I ν) t

variable [CompactSpace S] {I : Integration (N.remark ∅)}

/-- A given distortion can be kept fixed in the approximation. -/
theorem PolarParametrization.approximate (H : PolarParametrization N I)
    (A : MF.Realization (N.f '' P) (MF.space (N.f '' P))) (fin : P.Finite)
    {q : QuadraticDifferential (N.f '' P)} {μ : Ball N.X}
    (nz : ∃ z, z ∉ q.zeroLocus) (kp : 1 < K) (dir : TensorOf q ((K-1)/(K+1)) μ)
    (eq : projection I P μ = TeichmullerSpace.mk M) (t : ℝ) (ht : 1 < t) :
    ∃ (R : MarkedRiemannSurface S P) (C : Set S), RepresentsQC M R t ∧
      StrebelDirection N R C K := by
  let := N.f.compactSpace
  obtain ⟨x,rfl⟩ := A.form.surjective q
  have ne : x.val ≠ 0 := fun e => nz.choose_spec (A.zero x e nz.choose)
  let D : Set ↥(MF.space (N.f '' P)) := {u | u.val ∈ MF.simple (N.f '' P)}
  have cl : x ∈ closure D := by
    apply closure_subtype.mpr
    refine closure_mono ?_ (MF.simple_dense_away_zero x.property ne)
    exact fun f hf => ⟨⟨f,subset_closure (.inr hf)⟩,hf,rfl⟩
  obtain ⟨y,hy,h⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually
    (H.continuous A.form A.continuous x nz K kp μ dir t ht)).exists
  obtain ⟨c,B,m,core,full⟩ := A.filling (fin.image N.f) hy
  have pos : 0 < K+1 := by linarith
  obtain ⟨ν,r⟩ := tensorOf_exists (fin.image N.f) (A.form y)
    (div_nonneg (sub_nonneg.mpr kp.le) pos.le) ((div_lt_iff₀ pos).mpr (by linarith))
  have f : RepresentsQC M (polarEnd N I μ) 1 :=
    represents_of_equivalent (TeichmullerSpace.mk_eq_mk.mp eq.symm)
  have hc := Essential.image c.property N.f.symm
  rw [N.f.image_symm,preimage_image_eq _ N.f.injective] at hc
  refine ⟨polarEnd N I ν,_,?_,kp.le,hc,B,A.form y,m,?_,full,ν,r.1,I.solves ν,r.cylinder B m.1⟩
  · simpa only [one_mul] using f.trans (h ν r)
  · rw [image_preimage_eq _ N.f.surjective]
    exact core

end FiniteType
end Surface
end
