/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.TeichmullerExistence
public import Foundations.TeichmullerSpaces.Hubbard.Defs
public import Foundations.TeichmullerSpaces.Hubbard.ExtremalEstimate

@[expose] public section
/-! # Teichmüller's existence and uniqueness theorems

The surface is a compactification with a finite marked set. All isotopies
fix the labelled points relative to the markings. Dilatation is tested in both directions
by ring domains, as in the geometric definition of quasiconformality. The Teichmüller direction is specified by its Beltrami tensor.
-/
open Surface Surface.FiniteType Thurston Set
open scoped Manifold
noncomputable section
namespace Surface
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- Teichmüller's uniqueness theorem. Every Teichmüller map minimizes
dilatation in its relative marking class. At equality the competitor differs
by a conformal target automorphism. On a punctured surface of negative Euler
characteristic, including a closed surface of genus at least two, it is the
same map. The automorphism clause covers the exceptional low-complexity
surfaces, including translations of the unmarked torus. -/
theorem _root_.Teichmuller.teichmuller_uniqueness [CompactSpace S] (fin : P.Finite)
    (M N : MarkedRiemannSurface S P) {K : ℝ} {h : M.X ≃ₜ N.X}
    (teich : Surface.FiniteType.TeichmullerMap M N K h) {L : ℝ} (g : M.X ≃ₜ N.X)
    (qc : Surface.FiniteType.RingQC L g)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P) :
    K ≤ L ∧ (L = K →
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h.symm.trans g) ∧
       MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g.symm.trans h)) ∧ (Surface.FiniteType.Negative S P → g = h)) := by
  refine Teichmuller.Hubbard.uniqueness_of_horizontal_estimates M N fin teich qc iso ?_
  intro gt q μ area _ _ C H speed
  obtain ⟨δ,_,rect,_⟩ := Teichmuller.Hubbard.lemma_5_3_9 M N fin teich qc iso area speed
  exact ⟨δ,rect⟩

end Surface
end
