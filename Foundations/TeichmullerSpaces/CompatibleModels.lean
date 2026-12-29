/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.SphereStraighteningModels
public import Foundations.HyperbolicSurfaces.FTGeodesics

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon
/-! # Compatibility with holomorphic finite coverings and forgetful maps -/
open Surface Thurston Set Function
open scoped Manifold ContDiff unitInterval
noncomputable section
namespace Surface
open Collar Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P Q : Set S}

attribute [local instance] Punctured.topology Punctured.hausdorff Punctured.charted Punctured.analytic
  GeodesicModel.topology GeodesicModel.hausdorff GeodesicModel.charted GeodesicModel.analytic
  MarkedRiemannSurface.topology MarkedRiemannSurface.hausdorff MarkedRiemannSurface.charted
  MarkedRiemannSurface.analytic

namespace GeodesicModel
variable {x : TeichmullerSpace S P} (B : GeodesicModel x) (a : S ≃ₜ S)
  (ia : SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap a.toContinuousMap P)

include ia in
theorem isotopic_coord (g : ClosedGeodesic B.cover) :
    CurveIsotopic P (B.curve g) ((a ∘ B.coord) '' g.trace) :=
  ⟨a,ia,by rw [curve,image_image]; rfl⟩

def change (h : SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap a.toContinuousMap P) :
    GeodesicModel x where
  X := B.X
  cover := B.cover
  mark := B.mark.trans (a.subtype (fun z => by
    change z ∉ P ↔ a z ∉ P
    have im : a '' P = P := by
      obtain ⟨H,_⟩ := h
      have u : EqOn a id P := fun p hp => (H.apply_one p).symm.trans (H.eq_fst 1 hp)
      rw [u.image_eq,Set.image_id]
    exact not_congr (by conv => rhs; rw [← im]
                        exact a.injective.mem_set_image.symm)))
  straightens := by
    intro C hc
    obtain ⟨g,hg,iso⟩ := B.straightens C hc
    exact ⟨g,hg,iso.trans (B.isotopic_coord a h g)⟩
  realizes := by
    intro g hg
    have iso := B.isotopic_coord a h g
    exact ⟨iso.essential (B.realizes _ hg).1,(isotopic_length iso x).symm.trans (B.realizes _ hg).2⟩
end GeodesicModel

/-- Compatibility follows from the individual conformal realizations
of the target and source. The isotopy of the source marking is absorbed
by changing the coordinates of the second model. -/
theorem External.covering_geodesics (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    (fin : P.Finite) (hp : 3 ≤ P.ncard) (f : S → S)
    (surj : Function.Surjective f) (fib : ∀ p, (f ⁻¹' {p}).Finite)
    (cov : IsCoveringMapOn f Pᶜ) (M : MarkedRiemannSurface S P)
    (N : MarkedRiemannSurface S (f ⁻¹' P)) (hol : PullbackPair f (M.remark (f ⁻¹' P)) N) :
    ∃ (A : GeodesicModel (TeichmullerSpace.mk M))
      (B : GeodesicModel (TeichmullerSpace.mk N)), A.Compatible f B := by
  have fq : (f ⁻¹' P).Finite := fin.preimage' (fun p _ => fib p)
  have hq : 3 ≤ (f ⁻¹' P).ncard := by
    have n := Set.ncard_image_le (f := f) fq
    rw [image_preimage_eq _ surj] at n
    exact hp.trans n
  obtain ⟨A,ca⟩ := External.punctured_uniformization sphere fin hp M
  obtain ⟨B,cb⟩ := External.punctured_uniformization sphere fq hq N
  obtain ⟨b,r,iso,dr,comm⟩ := hol
  let a := N.f.trans b.symm
  have ia : SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap a.toContinuousMap (f ⁻¹' P) := by
    have t := iso.postcomp b.symm
    rwa [show b.symm.toContinuousMap.comp b.toContinuousMap =
      (Homeomorph.refl S).toContinuousMap from by ext; exact b.symm_apply_apply _] at t
  let V := (B.model sphere fq cb).change a ia
  let U := A.model sphere fin ca
  have d : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (r ∘ (N.f ∘ B.coord)) := dr.comp cb
  have dc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => M.f (f (V.mark z).val)) := by
    rw [show (fun z => M.f (f (V.mark z).val)) = r ∘ (N.f ∘ B.coord) from
      funext fun z => (comm (V.coord z)).symm.trans
        (congrArg r (b.apply_symm_apply (N.f (B.coord z))))]
    exact d
  obtain ⟨u,du,eq⟩ := A.conformal_lift ca fin f V.mark dc
  exact ⟨U,V,GeodesicModel.compatible_of_cover f U V u cov du fib eq⟩

theorem same_model_class {x : TeichmullerSpace S Q} (B : GeodesicModel x)
    (h k : ClosedGeodesic B.cover) (hh : h.Simple) (hk : k.Simple)
    (iso : CurveIsotopic Q (B.curve h) (B.curve k)) : ClassImage id h k := by
  apply (class_iff B B (j := id) (fun _ => rfl) h k).mpr
  exact of_iso (curve_simple B h hh) (curve_simple B k hk) (curve_avoid B h)
    (by rwa [curve_range,curve_range])

theorem External.filling_models (sphere : Nonempty (S ≃ₜ OnePoint ℂ))
    {Q : Set S} (fin : Q.Finite) (hp : 3 ≤ P.ncard) (sub : P ⊆ Q)
    (x : TeichmullerSpace S Q) :
    ∃ (A : GeodesicModel (TeichmullerSpace.forget sub x)) (B : GeodesicModel x)
      (R : Finset A.X) (j : Filling B.X R),
      (∀ y, A.coord (j.incl y) = B.coord y) ∧
      (∀ (g : ClosedGeodesic A.cover) (h : ClosedGeodesic B.cover),
        g.Simple → h.Simple → (j.SameClass g h ↔ CurveIsotopic P (A.curve g) (B.curve h))) ∧
      (∀ h k : ClosedGeodesic B.cover, h.Simple → k.Simple →
        CurveIsotopic Q (B.curve h) (B.curve k) → ClassImage id h k) := by
  let := HasStraightening.of_sphere sphere
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S Q) x
  let := sphere.some.symm.compactSpace
  obtain ⟨A,B,R,j,ca,cb,mark,classes⟩ := Surface.FiniteType.filling_models fin (Or.inl ⟨sphere,hp⟩) sub M
  let U := A.model sphere (fin.subset sub) ca
  let V := B.model sphere fin cb
  exact ⟨U,V,R,j,mark,classes,same_model_class V⟩

end Surface
end
