/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Equivalence
public import TeichmullerSpace.TransportCurves
public import TeichmullerSpace.TeichTransport
public import TeichmullerSpace.GlobalDynamics
public import TeichmullerSpace.LevyPowers
public import TeichmullerSpace.Basilica

@[expose] public section
/-! # What remains in the characterization and rigidity problems

The reductions below introduce no global axioms. In particular the two
geometric inputs to the last theorem are explicit hypotheses.
-/
open Surface Set Matrix Filter Topology
open scoped Manifold OnePoint
namespace Thurston
open Sphere
open scoped Thurston.Sphere

section Equivalence

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  [ChartedSpace Plane S] [ChartedSpace Plane T]
  {F : ThurstonMap S} {G : ThurstonMap T}

/-- On the standard sphere the identity square is a realization of any
holomorphic Thurston map. -/
theorem ThurstonMap.realizes_self (B : ThurstonMap Y)
    (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B.f) : Realizes B B.f :=
  ⟨Homeomorph.refl Y, Homeomorph.refl Y, positiveId, positiveId,
    rationalOnSphere_of_mdifferentiable h (B.fiber_finite ∞),
    ⟨ContinuousMap.HomotopyRel.refl _ _, fun _ => (Homeomorph.refl _).isHomeomorph⟩, fun _ => rfl⟩

/-- The definition using polynomial fractions agrees with equivalence
to a holomorphic Thurston map on the standard Riemann sphere. -/
theorem ThurstonMap.rational_iff_equivalent_holomorphic (F : ThurstonMap S) :
    RationalRealization F ↔ ∃ B : ThurstonMap Y,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B.f ∧ Nonempty (ThurstonEquiv F B) := by
  constructor
  · rintro ⟨R, hr⟩
    obtain ⟨B, rfl, e⟩ := hr.asThurstonMap
    obtain ⟨_, _, _, _, r, _⟩ := hr
    exact ⟨B, r.mdifferentiable, e⟩
  · rintro ⟨B, hB, ⟨D⟩⟩
    exact ⟨B.f, D.pull_realization (B.realizes_self hB)⟩

/-- A reduction of rigidity to the rational reference case, with no
analytic input about the pullback metric. -/
theorem rigidity_iff_standard :
    Rigidity ↔ ∀ B : ThurstonMap Y, B.HyperbolicOrbifold →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B.f →
      ∀ T, Realizes B T → MobiusConjugate B.f T := by
  constructor
  · exact fun h B hyp d T ht => h Y B hyp B.f T (B.realizes_self d) ht
  · intro h X _ _ _ _ _ _ _ M hyp R T hr ht
    obtain ⟨B, rfl, ⟨D⟩⟩ := hr.asThurstonMap
    obtain ⟨_, _, _, _, r, _⟩ := hr
    exact h B (D.hyperbolic.mp hyp) r.mdifferentiable T ((D.realizes_iff T).mp ht)

variable [T2Space S] [CompactSpace S] [T2Space T] [CompactSpace T]

theorem ThurstonEquiv.obstruction_iff (D : ThurstonEquiv F G) :
    HasObstruction F ↔ HasObstruction G :=
  F.obstruction_invariant G D.a D.b D.marks D.iso D.square

/-- Both conclusions also hold for the whole equivalence class of the
basilica, with arbitrary reference sphere and markings. -/
theorem Basilica.equivalent_case (D : ThurstonEquiv F Basilica.F) :
    F.HyperbolicOrbifold ∧ RationalRealization F ∧ ¬ HasObstruction F ∧
      ∀ R T, Realizes F R → Realizes F T → MobiusConjugate R T :=
  ⟨D.hyperbolic.mpr Basilica.hyperbolic, ⟨_, D.pull_realization Basilica.realization⟩,
    mt D.obstruction_iff.mp Basilica.noObstruction,
    fun R T r t => Basilica.rigidity ((D.realizes_iff R).mp r) ((D.realizes_iff T).mp t)⟩

variable [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S]
  [SecondCountableTopology T] [ConnectedSpace T] [OrientedSurface T]

theorem ThurstonEquiv.sigma_conjugate (D : ThurstonEquiv F G) :
    ∃ e : TeichmullerSpace T G.P ≃ TeichmullerSpace S F.P,
      ∀ τ, F.sigma (e τ) = e (G.sigma τ) :=
  F.sigma_equiv G D.a D.b D.marks D.iso D.square D.posA.pull D.posA.symm.pull

end Equivalence

/-- The geometric estimate still needed for necessity. Only holomorphic
maps on the standard sphere occur in this statement. -/
def RationalWeights : Prop :=
  ∀ B : ThurstonMap Y, B.HyperbolicOrbifold → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B.f →
    ∀ (n : ℕ) (Γ : StableMulticurve B n),
      ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (Γ.matrix *ᵥ v) i < v i

theorem rationalWeights_iff_necessity : RationalWeights ↔
    ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace Plane S]
      (F : ThurstonMap S), F.HyperbolicOrbifold → RationalRealization F → ¬ HasObstruction F := by
  constructor
  · intro w S _ _ _ _ F hyp h
    obtain ⟨B, d, ⟨D⟩⟩ := F.rational_iff_equivalent_holomorphic.mp h
    exact mt D.obstruction_iff.mp
      ((noObstruction_iff_strict_weights B).mpr (w B (D.hyperbolic.mp hyp) d))
  · intro h B hyp d
    exact (noObstruction_iff_strict_weights B).mp (h Y B hyp ⟨B.f, B.realizes_self d⟩)

/-- A sufficient dynamical input. It only asks for one accumulating
orbit in the unobstructed case and uniformization at its limit. -/
def PullbackDynamics : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [CompactSpace S] [ChartedSpace Plane S] [OrientedSurface S]
    (F : ThurstonMap S), F.HyperbolicOrbifold →
    ∃ _m : MetricSpace (TeichmullerSpace S F.P), StrictIterate F.sigma ∧
      (¬ HasObstruction F → ∃ (x : TeichmullerSpace S F.P)
        (M : MarkedRiemannSurface S F.P) (φ : ℕ → ℕ), Uniformizable M ∧ StrictMono φ ∧
          Tendsto (fun i => F.sigma^[φ i] x) atTop (𝓝 (TeichmullerSpace.mk M)))

theorem rigidity_of_dynamics (d : PullbackDynamics) : Rigidity := by
  intro S _ _ _ _ _ _ _ F hyp R T r t
  obtain ⟨m, strict, _⟩ := d S F hyp
  exact ThurstonMap.rigidity_of_unique_fixedPoint hyp strict.unique r t

/-- Conditional assembly of the two target statements. The unresolved
inputs are named directly in the theorem's type. -/
theorem characterization_and_rigidity (w : RationalWeights) (d : PullbackDynamics) :
    Characterization ∧ Rigidity := by
  refine ⟨?_, rigidity_of_dynamics d⟩
  intro S _ _ _ _ _ _ _ F hyp
  refine ⟨rationalWeights_iff_necessity.mp w S F hyp, ?_⟩
  intro noObs
  obtain ⟨m, strict, returns⟩ := d S F hyp
  obtain ⟨x, M, φ, hu, hm, ht⟩ := returns noObs
  exact F.rational_iff_uniformizable_fixedPoint.mpr ⟨M, hu, strict.fixed_of_subseq hm ht⟩

end Thurston
