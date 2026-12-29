/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.SingleCylinder
public import Foundations.TeichmullerSpaces.Extremal.LimitSharpness

@[expose] public section
open RiemannSurface.Flat Surface Surface.FiniteType
/-! # Embedded heights on finite-type surfaces

The area inequality from DH Proposition 4.3 suffices for height
maximality. Its straightness clause is unnecessary here, so this argument
also works on the unmarked torus. -/
open Surface Thurston Set MeasureTheory Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Extremal

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S] {P : Set S}

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

theorem finite_single_isGreatest (M : MarkedRiemannSurface S P) (C : Set S)
    (fin : P.Finite)
    (q : QuadraticDifferential (M.f '' P)) (A : Cylinder (M.f '' P))
    (maximal : (Presentation.charts M.X).Maximal q A)
    (core : CurveIsotopic (M.f '' P) A.core (M.f '' C))
    (full : (Presentation.charts M.X).Almost (fun x => x ∈ A.region)) :
    IsGreatest {h | ∃ R : MarkedRiemannSurface S P, TeichmullerSpace.mk R =
      TeichmullerSpace.mk M ∧ RepresentsCylinder R C true h} A.modulus := by
  let := M.f.compactSpace
  have closed : (Presentation.charts M.X).ClosedLeaves q :=
    (Presentation.charts M.X).almost_mono full (fun _ h => ⟨A,maximal,h⟩)
  refine ⟨⟨M,rfl,A.represents_height core⟩,?_⟩
  rintro h ⟨R,eq,test⟩
  obtain ⟨B,rfl,iso⟩ := height_to_cylinder (same_test eq test)
  have bd := (RiemannSurface.groetzsch_finite_type (.charts M.X) (fin.image M.f) q
    closed A B maximal (iso.trans core.symm)).1
  have bound := area_bound_of_full_cylinder q A maximal.1 full B.region
  exact le_of_mul_le_mul_right (bd.trans bound) (pow_pos A.cpos 2)

theorem finite_single_height (M : MarkedRiemannSurface S P) (C : Set S)
    (fin : P.Finite)
    (q : QuadraticDifferential (M.f '' P)) (A : Cylinder (M.f '' P))
    (maximal : (Presentation.charts M.X).Maximal q A)
    (core : CurveIsotopic (M.f '' P) A.core (M.f '' C))
    (full : (Presentation.charts M.X).Almost (fun x => x ∈ A.region)) :
    cylinderHeight (TeichmullerSpace.mk M) C true = A.modulus :=
  (finite_single_isGreatest M C fin q A maximal core full).csSup_eq

theorem finite_height_attained (M : MarkedRiemannSurface S P) {C : Set S}
    (fin : P.Finite) (hc : Essential P C) :
    ∃ A : Cylinder (M.f '' P), CurveIsotopic (M.f '' P) A.core (M.f '' C) ∧
      IsGreatest {h | ∃ R : MarkedRiemannSurface S P, TeichmullerSpace.mk R =
        TeichmullerSpace.mk M ∧ RepresentsCylinder R C true h} A.modulus := by
  let := M.f.compactSpace
  let Γ : CurveSystem (M.f '' P) 1 :=
    ⟨one_pos,fun _ => M.f '' C,fun _ => hc.image M.f,
      fun i j ne => (ne (Subsingleton.elim i j)).elim,
      fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
  obtain ⟨q,⟨_,A,_,_,info,_,all⟩,_⟩ :=
    RiemannSurface.jenkins_strebel_moduli_assigned_finite_type (.charts M.X) (fin.image M.f)
      Γ (fun _ => 1) (fun _ => one_pos)
  refine ⟨A 0,(info 0).2.1,finite_single_isGreatest M C fin
    q (A 0) (info 0).1 (info 0).2.1 ?_⟩
  apply (Presentation.charts M.X).almost_mono all
  rintro x ⟨i,hi⟩
  rwa [Subsingleton.elim i 0] at hi

theorem finite_height_bounded {C : Set S} (fin : P.Finite)
    (M : MarkedRiemannSurface S P) (hc : Essential P C) :
    BddAbove {h | ∃ R : MarkedRiemannSurface S P, TeichmullerSpace.mk R =
      TeichmullerSpace.mk M ∧ RepresentsCylinder R C true h} := by
  obtain ⟨A,_,maximal⟩ := finite_height_attained M fin hc
  exact ⟨A.modulus,maximal.2⟩

end Teichmuller.Extremal
end
