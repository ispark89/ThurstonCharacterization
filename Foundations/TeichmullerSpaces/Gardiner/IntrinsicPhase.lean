/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.PackedArea
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteZeros19

@[expose] public section
open Set Filter Topology MeasureTheory Surface Surface.FiniteType
open Quasiconformal.Tensor Surface.SphereQuadratic
open scoped Manifold ContDiff BigOperators ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N : MarkedRiemannSurface S P}

variable [CompactSpace S] {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] (fin : P.Finite) (A : PreferredPacking M.X)
  (C : A.Model (P := M.f '' P) Q)


theorem packed_cotangent_equality (cover : A.Covers) :
    CotangentEquality (M := M) (A.pairing (fin.image M.f) C) := by
  let : CompactSpace M.X := M.f.compactSpace
  intro μ q _ qn eq
  have unit := (C.norm_eq q).trans qn
  exact ⟨C.form q,(A.totalMass_eq_area cover _).symm.trans unit,
    A.direction (fin.image M.f) cover μ _ unit eq⟩

theorem extremal_intrinsic_phase (cover : A.Covers)
    (triv : TrivialDirections (M := M) (A.pairing (fin.image M.f) C))
    (a : MarkedSolution M N) (opt : a.Extremal) :
    ‖a.μ.val‖ = 0 ∨ ∃ φ : QuadraticDifferential (M.f '' P), φ.area univ = 1 ∧ ∀ p : Param M.X, ∀ᵐ z : ℂ, z ∈ p.U →
      ∀ e : Coordinate M.X, p.f z ∈ e.val.source →
        a.μ.val p z = (‖a.μ.val‖:ℂ) *
          phase (φ.coeff e (e.val (p.f z)) * deriv (e.val ∘ p.f) z ^ 2) := by

  rcases (norm_nonneg a.μ.val).eq_or_lt with h|h
  · exact Or.inl h.symm
  obtain ⟨q,qn,p⟩ := extremal_packed_phase fin A C cover triv a opt h
  exact Or.inr ⟨C.form q,(A.totalMass_eq_area cover _).symm.trans
    ((C.norm_eq q).trans qn),p⟩

end Teichmuller.Gardiner
end
