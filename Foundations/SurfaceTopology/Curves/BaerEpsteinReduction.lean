/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Representatives.AxisPrimitive
public import Foundations.SurfaceTopology.Annulus.AnnularIsotopy
public import Foundations.HyperbolicSurfaces.Collar.Straighten

@[expose] public section
open HyperbolicSurface.Representatives
/-! # An abstract reduction from geodesic straightening to ambient isotopy

The marked-sphere proof for essential curves is in SphereStraightening.
This separate reduction records what follows from the all-loop version,
including inessential curves.
-/
open Set Function Surface Thurston
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface.Collar.Cuts
open Curves
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y]

/-- The compact-core criterion now gives a simple primitive representative
of a simple closed loop in any hyperbolic surface. -/
theorem simple_geodesic_of_compact_core (D : Cover Y) {f : ℝ → Y}
    (hf : Simple f) (K : Set Y) (hk : IsCompact K)
    (nontrivial : ∀ y : Y, ¬ Move ∅ f (fun _ => y))
    (hits : ∀ g : ℝ → Y, Continuous g → Periodic g 1 →
      Move ∅ f g → ∃ t, g t ∈ K) :
    ∃ g : ClosedGeodesic D, g.Simple ∧ Move ∅ f (fun t => g.path (g.length*t)) := by
  obtain ⟨g,L,pos,per,mv⟩ := geodesic_of_compact_core D f hf.cont hf.period K hk nontrivial hits
  have sg := Holonomy.simple_of_periodic_geodesic hf g pos per mv
  have eq := Holonomy.primitive_of_periodic_geodesic hf g pos per mv
  exact ⟨g,sg,eq ▸ mv⟩

end Surface.Collar.Cuts

namespace Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] {P : Set S}
attribute [local instance] UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic

/-- The unoriented Baer–Epstein implication required by the marked
sphere proof. A proposition, not an axiom. -/
def FreeImpliesAmbientIsotopy (P : Set S) : Prop :=
  ∀ f g : ℝ → S, Simple f → Simple g → Move P f g →
    CurveIsotopic P (range f) (range g)

/-- On a sphere, the remaining Baer–Epstein implication alone completes
the original ambient-isotopy geodesic representative conclusion.
No existence or uniqueness of geodesic representatives is used. -/
theorem sphere_straightens_of_ambient (sphere : S ≃ₜ OnePoint ℂ)
    (fin : P.Finite) (A : UniformizedSurface P) (D : Collar.Cover A.X)
    (top : FreeImpliesAmbientIsotopy P) (C : Set S) (hc : Surface.FiniteType.Essential P C) :
    ∃ g : Collar.ClosedGeodesic D, g.Simple ∧
      CurveIsotopic P C ((fun z => (A.mark z).val) '' g.trace) := by
  have he : EssentialCurve P C := (Surface.FiniteType.essential_sphere ⟨sphere⟩).mp hc
  let e := he.1.some.symm
  have s := walk_simple e
  have r := walk_range e
  obtain ⟨g,sg,mv⟩ := sphere_simple_geodesic sphere fin s (r.symm ▸ he) A D
  obtain ⟨sl,rl⟩ := Collar.Cuts.simple_route g sg
  let j (z : A.X) := (A.mark z).val
  have cj : Continuous j := continuous_subtypeVal.comp A.mark.continuous
  have ji : Injective j := Subtype.val_injective.comp A.mark.injective
  let k : ℝ → S := j ∘ Collar.Cuts.route g
  have sk : Simple k := ⟨cj.comp sl.cont,sl.period.comp j,
    fun s t eq => sl.inj s t (ji eq)⟩
  have iso := top (walk e) k s sk mv
  have rk : range k = j '' g.trace := (range_comp _ _).trans (congrArg (j '' ·) rl)
  rw [r,rk] at iso
  exact ⟨g,sg,iso⟩

end Surface.Curves
end
