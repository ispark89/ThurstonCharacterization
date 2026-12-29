/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Collar.Packing
public import Foundations.TeichmullerSpaces.Distortion

@[expose] public section
/-! # DH §7, pp. 283–285. Theorem 7.1 is in Asymptotic.
The metric is specified by its extremal-distance formula so these estimates
apply to arbitrary finite marked spheres, without a map F. In §8 we
specialize to P = P_F. The spectrum there uses essential simple curves.
-/
open Surface Thurston Set
open scoped Manifold ContDiff
open Surface.Collar
noncomputable section
namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

/-- Also allow a non-simple closed curve. Interpret the height using
holomorphic annuli with that free homotopy class as core. -/
def LoopCylinder (M : MarkedRiemannSurface S P) (γ : ContinuousMap unitInterval S)
    (h : ℝ) : Prop :=
  letI := M.topology
  letI := M.charted
  0 < h ∧ ∃ u : ℂ → M.X,
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (strip h) ∧
    (∀ z ∈ strip h, u z ∉ M.f '' P) ∧ (∀ z ∈ strip h, u (z + 1) = u z) ∧
    ∃ H : ContinuousMap (unitInterval × unitInterval) S,
      (∀ z, H z ∉ P) ∧ (∀ t, H (t, 0) = H (t, 1)) ∧
      (∀ s, H (0, s) = γ s) ∧ ∀ s, M.f (H (1, s)) = u (s : ℝ)

/-- The set of heights before taking the supremum. -/
def loopHeights (x : TeichmullerSpace S P) (γ : ContinuousMap unitInterval S) : Set ℝ :=
  {h : ℝ | ∃ M : MarkedRiemannSurface S P,
    TeichmullerSpace.mk M = x ∧ LoopCylinder M γ h}

def loopLength (τ : TeichmullerSpace S P) (γ : ContinuousMap unitInterval S) : ℝ :=
  Real.pi / (2 * sSup (loopHeights τ γ))

/-- One traversal of a topological circle, based at angle −π. -/
def traverse {C : Set S} (e : Circle ≃ₜ C) : ContinuousMap unitInterval S where
  toFun s := (e (Circle.exp (2 * Real.pi * (s : ℝ) - Real.pi)) : S)
  continuous_toFun := continuous_subtypeVal.comp (e.continuous.comp
    (Circle.exp.continuous.comp (by fun_prop)))

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
    [ChartedSpace Plane S] [OrientedSurface S] in
theorem traverse_circle {C : Set S} (e : Circle ≃ₜ C) :
    traverse e 0 = traverse e 1 ∧ range (traverse e) = C := by
  constructor
  · have eq : Circle.exp (2 * Real.pi * (↑(0 : unitInterval) : ℝ) - Real.pi) =
        Circle.exp (2 * Real.pi * (↑(1 : unitInterval) : ℝ) - Real.pi) := by
      apply Circle.exp_eq_exp.mpr
      exact ⟨-1, by simp; ring⟩
    exact congrArg (fun z => (e z : S)) eq
  · ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact (e _).property
    · intro hx
      let z := e.symm ⟨x, hx⟩
      let t := (Complex.arg z + Real.pi) / (2 * Real.pi)
      have p := Real.pi_pos
      have ht : t ∈ unitInterval := by
        exact ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg z]) (by positivity),
          (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [Complex.arg_le_pi z])⟩
      refine ⟨⟨t, ht⟩, ?_⟩
      change (e (Circle.exp (2 * Real.pi * t - Real.pi)) : S) = x
      rw [show 2 * Real.pi * t - Real.pi = Complex.arg z by
            unfold t; field_simp; ring, Circle.exp_arg]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

def cutoff : ℝ := -Real.log Collar.shortLimit

/-- A hyperbolic realization of a marked punctured sphere. The parametrization
returns a subset of the reference sphere. Lengths are compared to the cyclic
cover convention of Distortion, independently of representatives. -/
structure GeodesicModel (x : TeichmullerSpace S P) where
  X : Type
  [topology : TopologicalSpace X]
  [hausdorff : T2Space X]
  [charted : ChartedSpace ℂ X]
  [analytic : IsManifold 𝓘(ℂ) ω X]
  cover : Cover X
  mark : X ≃ₜ ↥(Pᶜ)
  straightens : ∀ C, EssentialCurve P C → ∃ g : ClosedGeodesic cover,
    g.Simple ∧ CurveIsotopic P C ((fun p => (mark p).val) '' g.trace)
  realizes : ∀ g : ClosedGeodesic cover, g.Simple →
    EssentialCurve P ((fun p => (mark p).val) '' g.trace) ∧
    geodesicLength x ((fun p => (mark p).val) '' g.trace) = g.length

attribute [local instance] GeodesicModel.topology GeodesicModel.hausdorff
  GeodesicModel.charted GeodesicModel.analytic

namespace GeodesicModel

variable {x : TeichmullerSpace S P} (A : GeodesicModel x)

def coord (p : A.X) : S := (A.mark p).val

def curve (g : ClosedGeodesic A.cover) : Set S := A.coord '' g.trace

/-- A finite holomorphic cover preserves unit-speed parametrizations in
both directions. A lifted geodesic projects onto a primitive geodesic
possibly traversed several times. No length or degree estimate is assumed. -/
structure Compatible (f : S → S) {y : TeichmullerSpace S (f ⁻¹' P)}
    (B : GeodesicModel y) : Prop where
  lift : ∀ g : ClosedGeodesic A.cover, g.Simple → ∀ z, f z = A.coord (g.path 0) →
    ∃ h : ClosedGeodesic B.cover, h.Simple ∧ B.coord (h.path 0) = z ∧
      B.curve h = connectedComponentIn (f ⁻¹' A.curve g) z ∧
      ∀ t, f (B.coord (h.path t)) = A.coord (g.path t)
  project : ∀ h : ClosedGeodesic B.cover, h.Simple →
    ∃ g : ClosedGeodesic A.cover, ∀ t, f (B.coord (h.path t)) = A.coord (g.path t)

end GeodesicModel

/-- Length is invariant under isotopy, without taking logarithms. -/
theorem isotopic_length {C D : Set S} (iso : CurveIsotopic P C D)
    (x : TeichmullerSpace S P) : geodesicLength x C = geodesicLength x D := by
  have iff (M : MarkedRiemannSurface S P) (h : ℝ) :
      RepresentsCylinder M C false h ↔ RepresentsCylinder M D false h := by
    unfold RepresentsCylinder
    constructor
    · rintro ⟨p, u, a, b, c, d, e, f⟩
      exact ⟨p, u, a, b, c, d, iso.symm.trans e, f⟩
    · rintro ⟨p, u, a, b, c, d, e, f⟩
      exact ⟨p, u, a, b, c, d, iso.trans e, f⟩
  simp only [geodesicLength, cylinderHeight, iff]

/-- Equality of log-lengths does not require changing the representative
of a Teichmüller class. -/
theorem isotopic_weight {C D : Set S} (iso : CurveIsotopic P C D)
    (x : TeichmullerSpace S P) : logWeight x C = logWeight x D := by
  exact congrArg (fun l => -Real.log l) (isotopic_length iso x)

end Surface
end
