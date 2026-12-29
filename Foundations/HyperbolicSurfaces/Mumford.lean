/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.ThickCoordinates
public import Foundations.HyperbolicSurfaces.ThickBounds

@[expose] public section
open Teichmuller.Extremal
/-! # Compactness of the thick part of labelled moduli -/
open Surface Thurston Thurston.Sphere Set Function Filter Topology
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
theorem _root_.Surface.FiniteType.closed_thick [HasStraightening S] [CompactSpace S] (fin : P.Finite) (neg : Surface.FiniteType.Negative S P)
    (ε : ℝ) (pos : 0 < ε) :
    letI := Surface.FiniteType.metric fin neg.hasFiniteType
    IsClosed {x : TeichmullerSpace S P | ∀ C, Surface.FiniteType.Essential P C → ε ≤ geodesicLength x C} := by
  let := Surface.FiniteType.metric fin neg.hasFiniteType
  have test {C : Set S} (hc : Surface.FiniteType.Essential P C) :
      IsClosed {x : TeichmullerSpace S P | ε ≤ geodesicLength x C} := by
    have lip : LipschitzWith 2 (fun x : TeichmullerSpace S P => logWeight x C) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq,Surface.FiniteType.metric_dist fin neg.hasFiniteType,NNReal.coe_ofNat]
      exact Surface.FiniteType.log_length_bound fin neg hc x y
    have eq : {x : TeichmullerSpace S P | ε ≤ geodesicLength x C} =
        {x | logWeight x C ≤ -Real.log ε} := by
      ext x
      have a := (Surface.FiniteType.length_positive fin neg hc hc.1.some.symm x).1
      simp only [mem_ofPred_eq,logWeight,neg_le_neg_iff]
      exact (Real.log_le_log_iff pos a).symm
    rw [eq]
    exact isClosed_le lip.continuous continuous_const
  simp only [ofPred_forall]
  exact isClosed_iInter (fun C => isClosed_iInter fun h => test h)

namespace Labels
attribute [local instance] metric charts topologyMod

def Thick (ε : ℝ) (x : TeichmullerSpace S P) : Prop :=
  ∀ C, EssentialCurve P C → ε ≤ geodesicLength x C

theorem Thick.act {ε : ℝ} {x : TeichmullerSpace S P} (hx : Thick ε x) (a : PureMark P) :
    Thick ε (a.act x) := by
  intro C hc
  rw [change_length]
  exact hx _ (hc.image a.a (fixes_set a))

theorem closed_thick (F : ThurstonMap S) (hp : 3 ≤ F.P.ncard) (ε : ℝ) (pos : 0 < ε) :
    IsClosed {x : TeichmullerSpace S F.P | Thick ε x} := by
  let := HasStraightening.of_sphere F.sphere
  let := F.sphere.some.symm.compactSpace
  simpa only [Thick, Surface.FiniteType.essential_sphere F.sphere] using!
    (Surface.FiniteType.closed_thick (P := F.P) F.pcf (Or.inl ⟨F.sphere,hp⟩) ε pos)

theorem thick_compact (F : ThurstonMap S) (hp : 3 ≤ F.P.ncard) (ε : ℝ) (pos : 0 < ε) :
    ∃ K : Set (Moduli F), IsCompact K ∧ ∀ x, proj F x ∈ K ↔ Thick ε x := by
  obtain ⟨o⟩ := order_exists F hp
  obtain ⟨B,c,ok,bounds⟩ := compact_bounds o hp ε pos
  let K := proj F '' {x | Thick ε x}
  have sat (x) : proj F x ∈ K ↔ Thick ε x := by
    constructor
    · rintro ⟨y,hy,eq⟩
      obtain ⟨a,rfl⟩ := fiber F y x eq
      exact Thick.act hy a
    · exact fun h => ⟨x,h,rfl⟩
  have closed : IsClosed K := by
    apply (isClosed_coinduced (f := proj F)).mpr
    rw [show proj F ⁻¹' K = {x | Thick ε x} from Set.ext sat]
    exact closed_thick F hp ε pos
  refine ⟨K,(image_compact o B c ok).of_isClosed_subset closed ?_,sat⟩
  rintro _ ⟨x,hx,rfl⟩
  let z := chartAt (LabelSpace F) x x
  have rep : Realizes o z x := o.repr x x (mem_chart_source _ _)
  exact ⟨z,bounds z x rep hx,x,rep,rfl⟩

end Labels

section
variable [m : MetricSpace (TeichmullerSpace S P)]
local instance : TopologicalSpace (Quot (LabelRel P)) :=
  TopologicalSpace.coinduced (Quot.mk (LabelRel P)) inferInstance

/-- A metric with the same extremal formula is unique. The auxiliary
branched cover provides a normalized chart for the given puncture set. -/
theorem External.mumford (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hp : 3 ≤ P.ncard)
    (metric : ∀ x y : TeichmullerSpace S P, dist x y = extremalDistance x y)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ K : Set (Quot (LabelRel P)), IsCompact K ∧ ∀ x : TeichmullerSpace S P,
      Quot.mk (LabelRel P) x ∈ K ↔ ∀ C, EssentialCurve P C → ε ≤ geodesicLength x C := by
  obtain ⟨F,rfl⟩ := prescribe_marks sphere fin hp
  have eq : m = teichMetric F := by
    apply MetricSpace.ext
    apply congrArg (@Dist.mk (TeichmullerSpace S F.P))
    exact funext fun x => funext fun y => (metric x y).trans (teichMetric_dist F x y).symm
  subst m
  exact Labels.thick_compact F hp ε pos

end
end Surface
end
