/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.MarkedRiemannSurface

@[expose] public section

/-!
# The fixed point argument for Thurston pullback

The reference surface is compact in the intended application, with marked set P.
The arguments here also work on more general surfaces. They use the marking
model of Teichmüller space and isotopies rel P throughout.

For a map F, we first work with a relation on Teichmüller space. Our convention
is target first, source second. A point on the diagonal gives a holomorphic
realization by the argument of Douady and Hubbard, Proposition 2.3.
-/

open Surface
open scoped Manifold

universe u

namespace Thurston

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- A holomorphic map from N to M that represents F. We allow the source
marking b to vary by an isotopy rel P within the marking class of N. -/
def PullbackPair (F : S → S) (M N : MarkedRiemannSurface S P) : Prop :=
  letI := M.topology
  letI := N.topology
  letI := M.charted
  letI := N.charted
  ∃ (b : S ≃ₜ N.X) (g : N.X → M.X),
    SurfaceIsotopicRel b.toContinuousMap N.f.toContinuousMap P ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
    ∀ x, g (b x) = M.f (F x)

/-- A relation defined using *some* representatives. Its definition needs
neither uniformization nor the existence or uniqueness of pullbacks. -/
def PullbackRel (F : S → S) (τ υ : TeichmullerSpace S P) : Prop :=
  ∃ M N : MarkedRiemannSurface S P,
    TeichmullerSpace.mk M = τ ∧ TeichmullerSpace.mk N = υ ∧ PullbackPair F M N

/-- A single Riemann surface, a holomorphic self-map, and two markings
isotopic rel P that make the Thurston square commute. For a sphere, passage
from this definition to rational functions requires uniformization. -/
def HasHolomorphicRealization (F : S → S) (P : Set S) : Prop :=
  ∃ M : MarkedRiemannSurface S P,
    letI := M.topology
    letI := M.charted
    ∃ (b : S ≃ₜ M.X) (R : M.X → M.X),
      SurfaceIsotopicRel b.toContinuousMap M.f.toContinuousMap P ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) R ∧
      ∀ x, R (b x) = M.f (F x)

variable {F : S → S} {M N L : MarkedRiemannSurface S P}

/-- Change the source surface using the biholomorphism in TeichEquivalent.
The new marking is h ∘ b and the new holomorphic map is g ∘ h⁻¹. -/
theorem PullbackPair.changeSource (p : PullbackPair F M N)
    (e : TeichEquivalent N L) : PullbackPair F M L := by
  let := M.topology
  let := N.topology
  let := L.topology
  let := M.charted
  let := N.charted
  let := L.charted
  obtain ⟨b, g, hb, hg, comm⟩ := p
  obtain ⟨h, _, dhi, hmark⟩ := e
  refine ⟨b.trans h, g ∘ h.symm, (hb.postcomp h).trans hmark, hg.comp dhi, ?_⟩
  intro x
  change g (h.symm (h (b x))) = M.f (F x)
  rw [h.symm_apply_apply, comm]

/-- The diagonal criterion, before constructing a pullback function. -/
theorem diagonal_iff_realization (F : S → S) (P : Set S) :
    (∃ τ : TeichmullerSpace S P, PullbackRel F τ τ) ↔
      HasHolomorphicRealization F P := by
  constructor
  · rintro ⟨τ, M, N, hM, hN, p⟩
    have e : TeichEquivalent N M := TeichmullerSpace.mk_eq_mk.mp (hN.trans hM.symm)
    exact ⟨M, p.changeSource e⟩
  · rintro ⟨M, h⟩
    exact ⟨TeichmullerSpace.mk M, M, M, rfl, rfl, h⟩

/-- The fixed point criterion for any map with this pullback graph.
This argument uses no metric or orbifold hypothesis. -/
theorem fixedPoint_iff_realization (F : S → S) (P : Set S)
    (σ : TeichmullerSpace S P → TeichmullerSpace S P)
    (graph : ∀ τ υ, PullbackRel F τ υ ↔ σ τ = υ) :
    (∃ τ, Function.IsFixedPt σ τ) ↔ HasHolomorphicRealization F P := by
  rw [← diagonal_iff_realization]
  exact exists_congr fun τ => (graph τ τ).symm

end Thurston
