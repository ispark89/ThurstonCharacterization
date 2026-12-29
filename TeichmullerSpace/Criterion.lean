/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Uniformization
public import TeichmullerSpace.Obstruction

@[expose] public section
/-! # The pullback graph in rational coordinates -/
open Surface
open scoped Manifold OnePoint
namespace Thurston
open Sphere
open scoped Thurston.Sphere

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]

namespace ThurstonMap
variable (F : ThurstonMap S)

/-- When both points have sphere representatives, the pullback graph
is precisely the relation given by a rational commuting square. -/
theorem sigma_sphere_iff {a c : S ≃ₜ Y} (ha : PositiveMarking a) (hc : PositiveMarking c) :
    F.sigma (TeichmullerSpace.mk (ha.marked F.P)) = TeichmullerSpace.mk (hc.marked F.P) ↔
      ∃ (b : S ≃ₜ Y) (R : Y → Y), PositiveMarking b ∧ RationalOnSphere R ∧
        SurfaceIsotopicRel b.toContinuousMap c.toContinuousMap F.P ∧
          ∀ x, R (b x) = a (F.f x) := by
  let A := ha.marked F.P
  let B := hc.marked F.P
  let := A.topology
  let := A.charted
  let := B.topology
  let := B.charted
  constructor
  · intro eq
    obtain ⟨N, g, hg, comm⟩ := F.pullStructure A F.P
    let := N.topology
    let := N.charted
    let := N.analytic
    have hN : F.sigma (TeichmullerSpace.mk A) = TeichmullerSpace.mk N := by
      apply (F.sigma_graph _ _).mp
      exact ⟨A, N, rfl, rfl, N.f, g, ⟨ContinuousMap.HomotopyRel.refl _ _, fun _ =>
        N.f.isHomeomorph⟩, hg, comm⟩
    have e : TeichEquivalent N B := TeichmullerSpace.mk_eq_mk.mp (hN.symm.trans eq)
    obtain ⟨k, dk, di, hi⟩ := e
    let b : S ≃ₜ Y := N.f.trans k
    let R : Y → Y := g ∘ k.symm
    have sq (x : S) : R (b x) = a (F.f x) := by
      change g (k.symm (k (N.f x))) = _
      rw [k.symm_apply_apply, comm]
      rfl
    refine ⟨b, R, positive_of_biholomorph N k dk di,
      rationalOnSphere_of_mdifferentiable (R := R) (hg.comp di) ?_, hi, sq⟩
    apply ((F.fiber_finite (a.symm ∞)).image b).subset
    intro y hy
    obtain ⟨x, rfl⟩ := b.surjective y
    exact ⟨x, a.injective ((sq x).symm.trans
      ((show R (b x) = ∞ from hy).trans (a.apply_symm_apply ∞).symm)), rfl⟩
  · rintro ⟨b, R, _, hr, hb, comm⟩
    apply (F.sigma_graph _ _).mp
    exact ⟨A, B, rfl, rfl, b, R, hb, hr.mdifferentiable, comm⟩

/-- No uniformization assumption. It suffices that the fixed point itself
be represented by a marking to the standard Riemann sphere. -/
theorem rational_iff_sphere_fixedPoint :
    RationalRealization F ↔ ∃ (a : S ≃ₜ Y) (ha : PositiveMarking a),
      Function.IsFixedPt F.sigma (TeichmullerSpace.mk (ha.marked F.P)) := by
  constructor
  · rintro ⟨R, a, b, ha, _, hr, hi, comm⟩
    exact ⟨a, ha, ha.fixedPoint hr hi comm⟩
  · rintro ⟨a, ha, he⟩
    obtain ⟨b, R, hb, hr, hi, sq⟩ := (F.sigma_sphere_iff ha ha).mp he
    exact ⟨R, a, b, ha, hb, hr, hi, sq⟩

/-- The only surface needed for the converse is a uniformizable one
representing a fixed point. -/
theorem rational_iff_uniformizable_fixedPoint :
    RationalRealization F ↔ ∃ M : MarkedRiemannSurface S F.P,
      Uniformizable M ∧ Function.IsFixedPt F.sigma (TeichmullerSpace.mk M) := by
  rw [F.rational_iff_sphere_fixedPoint]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨ha.marked F.P, (uniformizable_iff _).mpr ⟨a, ha, rfl⟩, h⟩
  · rintro ⟨M, hu, h⟩
    obtain ⟨a, ha, e⟩ := (uniformizable_iff M).mp hu
    exact ⟨a, ha, e ▸ h⟩

/-- The classical criterion, conditional only on genus-zero uniformization
for the marked surfaces over the given reference sphere. -/
theorem rational_iff_fixedPoint (unif : ∀ M : MarkedRiemannSurface S F.P, Uniformizable M) :
    RationalRealization F ↔ ∃ τ, Function.IsFixedPt F.sigma τ := by
  refine ⟨RationalRealization.fixedPoint, ?_⟩
  rintro ⟨τ, ht⟩
  obtain ⟨M, rfl⟩ := Quotient.exists_rep (s := TeichSetoid S F.P) τ
  exact F.rational_iff_uniformizable_fixedPoint.mpr ⟨M, unif M, ht⟩

end ThurstonMap

/-- The existence part of the characterization in terms of sphere representatives.
This reduction does not use an unproved uniformization theorem. -/
theorem characterization_iff_sphere_fixedPoint :
    Characterization ↔
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
        [ConnectedSpace X] [CompactSpace X] [ChartedSpace Plane X] [OrientedSurface X]
        (G : ThurstonMap X), G.HyperbolicOrbifold →
          ((∃ (a : X ≃ₜ Y) (ha : PositiveMarking a),
            Function.IsFixedPt G.sigma (TeichmullerSpace.mk (ha.marked G.P))) ↔
            ¬ HasObstruction G) := by
  constructor
  · intro h X _ _ _ _ _ _ _ G hg
    exact G.rational_iff_sphere_fixedPoint.symm.trans (h X G hg)
  · intro h X _ _ _ _ _ _ _ G hg
    exact G.rational_iff_sphere_fixedPoint.trans (h X G hg)

end Thurston
