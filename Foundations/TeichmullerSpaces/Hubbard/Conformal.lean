/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.Rigidity
public import Foundations.TeichmullerSpaces.Hubbard.IsotopyOrientation
public import Foundations.Quasiconformal.Rings.UnitRigidity
public import Foundations.TeichmullerSpaces.Hubbard.Defs

@[expose] public section
/-! # The conformal case of Teichmüller uniqueness

Transport orientation through the isotopy by comparing the nonzero
displacements of two nearby points in a common target chart. This makes
unit ring dilatation sufficient for conformality of the competitor.
-/
open Surface Surface.FiniteType Thurston Set Filter Topology Function
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Hubbard
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- A unit-dilatation competitor in the prescribed relative marking
class is conformal in both directions. -/
theorem conformal_competitor (M N : MarkedRiemannSurface S P) {g : M.X ≃ₜ N.X}
    (qc : RingQC 1 g)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g.symm :=
  qc.biholomorphic_one M.f M.orientation g (orientation_of_isotopic iso N.orientation)

/-- Teichmüller uniqueness in the entire conformal case, including
exceptional surfaces whose automorphisms need not be rigid. -/
theorem teichmuller_uniqueness_one [CompactSpace S] (fin : P.Finite)
    (M N : MarkedRiemannSurface S P) {h : M.X ≃ₜ N.X}
    (teich : TeichmullerMap M N 1 h) {L : ℝ} (g : M.X ≃ₜ N.X)
    (qc : RingQC L g)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P) :
    1 ≤ L ∧ (L = 1 →
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h.symm.trans g) ∧
       MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g.symm.trans h)) ∧ (Negative S P → g = h)) := by
  refine ⟨qc.1,?_⟩
  intro eq
  subst L
  obtain ⟨dg,dgi⟩ := conformal_competitor M N qc iso
  obtain ⟨_,ih,_,_,case⟩ := teich
  rcases case with ⟨_,dh,dhi⟩ | ⟨lt,_⟩
  · exact ⟨⟨dg.comp dhi,dh.comp dgi⟩,fun neg =>
      equality_of_conformal_quotient fin neg M N ih iso (dg.comp dhi)⟩
  · exact (lt_irrefl _ lt).elim

open MeasureTheory Quasiconformal.Tensor

/-- The analytic input for rigidity can be checked off a finite set.
The coefficient here can be chosen separately at each preferred chart,
without constructing a global tensor. -/
theorem equality_of_local_equations [CompactSpace S] (fin : P.Finite)
    (M N : MarkedRiemannSurface S P) {h g : M.X ≃ₜ N.X}
    (ih : SurfaceIsotopicRel (M.f.trans h).toContinuousMap N.f.toContinuousMap P)
    (ig : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    {K L : ℝ} (qh : RingQC K h) (qg : RingQC L g)
    (eq : ∀ᶠ x in cofinite, ∃ μ : ℂ → ℂ, (∀ᵐ z : ℂ, ‖μ z‖ < 1) ∧
      LocalEq h x μ ∧ LocalEq g x μ) :
    (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h.symm.trans g) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g.symm.trans h)) ∧ (Negative S P → g = h) := by
  have dg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h.symm.trans g) := by
    apply External.qc_weyl ⟨L,qg⟩ ⟨K,qh⟩ (R := id) mdifferentiable_id (fun y => finite_singleton y)
    filter_upwards [eq] with x hx
    obtain ⟨μ,b,eh,eg⟩ := hx
    exact ⟨μ,b,eg,eh⟩
  have dh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g.symm.trans h) :=
    External.qc_weyl ⟨K,qh⟩ ⟨L,qg⟩ (R := id) mdifferentiable_id (fun y => finite_singleton y) eq
  exact ⟨⟨dg,dh⟩,fun neg => equality_of_conformal_quotient fin neg M N ih ig dg⟩

/-- For a fixed Teichmüller coefficient, it is enough to recover its
equation for the competitor on preferred charts off finitely many points. -/
theorem equality_of_preferred_tensor [CompactSpace S] (fin : P.Finite)
    (M N : MarkedRiemannSurface S P) {h g : M.X ≃ₜ N.X}
    (ih : SurfaceIsotopicRel (M.f.trans h).toContinuousMap N.f.toContinuousMap P)
    (ig : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    {μ : Ball M.X} (sol : Solves μ h) {L : ℝ} (qg : RingQC L g)
    (eq : ∀ᶠ x in cofinite, LocalEq g x (μ.val (localParam x))) :
    (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h.symm.trans g) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g.symm.trans h)) ∧ (Negative S P → g = h) := by
  obtain ⟨K,qh⟩ := sol.1
  apply equality_of_local_equations fin M N ih ig qh qg
  filter_upwards [eq] with x hx
  refine ⟨μ.val (localParam x),?_,sol.2 (localParam x) (h x),hx⟩
  exact (Surface.Beltrami.ae_bound (μ.val (localParam x))).mono
    (fun _ h => h.trans_lt (local_norm μ (localParam x)))

end Teichmuller.Hubbard
end
