/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Extremal.LimitSharpness
public import Foundations.TeichmullerSpaces.Extremal.AscoliExtremal
public import Foundations.RiemannSurfaces.Flat.SingleCylinder
public import Foundations.TeichmullerSpaces.Extremal.AffineStretch
public import Foundations.Quasiconformal.Tensor.SurfaceIntegration

@[expose] public section
open HyperbolicSurface.Representatives RiemannSurface.Flat Surface Surface.FiniteType
/-! # Attained sharpness in a prescribed cylinder direction

The choice of a fixed endpoint and a curve is distinct from prescribing
both endpoints. An embedded strip of height K times the optimal height
at N gives a matching lower bound for every map to N. -/
open Surface Thurston Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Extremal
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S] {P : Set S}
  {M N : MarkedRiemannSurface S P} {K : ℝ} {C : Set S}

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

local notation "H(" U "," V ")" => cylinderHeight (TeichmullerSpace.mk U) V true

/-- A selected map and curve attain both optimization problems. -/
def Realizes (M N : MarkedRiemannSurface S P) (C : Set S) (K : ℝ) : Prop :=
  RepresentsQC M N K ∧ Essential P C ∧ 0 < H(N,C) ∧ H(M,C) = K * H(N,C)

omit [CompactSpace S] in
theorem Realizes.matched (r : Realizes M N C K) : Matched M N := ⟨K,r.1,C,r.2⟩

omit [CompactSpace S] in
theorem Realizes.witness (r : Realizes M N C K) : HeightWitness M N K :=
  fun _ _ lt => ⟨C,r.2.1,r.2.2.1,(mul_lt_mul_of_pos_right lt r.2.2.1).trans_eq r.2.2.2.symm⟩

theorem Realizes.optimal [HasStraightening S] (r : Realizes M N C K) (fin : P.Finite) (neg : Negative S P) :
    (∀ J, LowerBound M N K J) ∧ qcInf M N = K ∧
    Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) = K ∧
    HeightExtremalPair M N := by
  have eq := HeightTransfer.sharp (height_transfer_negative fin neg M N) r.1 r.witness
  have lower : ∀ J, LowerBound M N K J := by
    rw [← eq]
    exact HeightTransfer.lower (height_transfer_negative fin neg M N)
  refine ⟨lower,le_antisymm r.1.inf_le (le_csInf ⟨K,r.1⟩ ?_),eq,
    extremal_negative_of_forward fin neg r.1 r.witness⟩
  rintro J ⟨g,h,_,i⟩
  exact lower J g h i

/-- It suffices to have a single test strip on the first surface and
one height maximizer on the second. -/
theorem realizes_of_strip [HasStraightening S] (fin : P.Finite) (neg : Negative S P) (hc : Essential P C)
    (f : RepresentsQC M N K) (test : RepresentsCylinder M C true (K * H(N,C))) :
    Realizes M N C K := by
  exact ⟨f,hc,embedded_height_positive N fin neg hc,le_antisymm (f.height_le fin neg hc)
    (le_csSup (embedded_bounded fin neg M hc) ⟨M,rfl,test⟩)⟩


/-- An affine map may have a finite exceptional set. No QC bound on the
map or its inverse, or optimality hypothesis on the source strip, enters. -/
theorem realizes_of_affine [HasStraightening S] (fin : P.Finite) (neg : Negative S P) (hc : Essential P C)
    {a b : ℝ} (bp : 0 < b) (ab : b ≤ a) {g : M.X ≃ₜ N.X} (aff : AffineStretch a b g)
    (orient : IsOrientationPreservingMarking (M.f.trans g))
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    (A : Cylinder (M.f '' P)) (B : Cylinder (N.f '' P))
    (ca : CurveIsotopic (M.f '' P) A.core (M.f '' C))
    (cb : CurveIsotopic (N.f '' P) B.core (N.f '' C))
    (cw : B.c = a*A.c) (ht : B.h = b*A.h)
    (q : QuadraticDifferential (N.f '' P))
    (mx : (Presentation.charts N.X).Maximal q B)
    (full : (Presentation.charts N.X).Almost (fun x => x ∈ B.region)) :
    Realizes M N C (a/b) := by
  apply realizes_of_strip fin neg hc ⟨g,aff.ring bp ab,orient,iso⟩
  rw [single_cylinder_height N C fin (neg.image N.f) q B mx cb full]
  have ap : 0 < a := bp.trans_le ab
  have e : a/b * B.modulus = A.modulus := by
    unfold Cylinder.modulus
    rw [ht,cw]
    field_simp
  rw [e]
  exact A.represents_height ca

theorem Approximable.of_stable_limits [HasStraightening S] (app : Approximable M N)
    (fin : P.Finite) (neg : Negative S P)
    (eq : ∀ J, EquiRepresentatives M N J) (rev : ∀ J, EquiRepresentatives N M J)
    (stable : ∀ J, StableRepresentativeLimits M N J) : HeightExtremalPair M N :=
  app.extremal fin neg fun J => compact_representatives (eq J) (rev J) le_rfl (stable J)

/-- Realizing a map at the optimal constant leaves no slack in the
measured cylinder. Transfer is used only on the given markings. -/
theorem realizes_of_expansion [HasStraightening S] (fin : P.Finite) (neg : Negative S P) (hc : Essential P C)
    (g : N.X ≃ₜ M.X) (mg : N.f.trans g = M.f) (qc : RingQC K g)
    (A : Cylinder (N.f '' P)) (iso : CurveIsotopic (N.f '' P) A.core (N.f '' C))
    (ha : H(N,C) = A.modulus)
    (B : Cylinder (g '' (N.f '' P))) (hb : B.modulus = K * A.modulus)
    (core : B.core = g '' A.core) : Realizes M N C K := by
  have f : RepresentsQC N M K := by
    refine ⟨g,qc,?_,?_⟩
    · rw [mg]; exact M.orientation
    · rw [mg]
      exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => M.f.isHomeomorph⟩
  apply realizes_of_strip fin neg hc f.symm
  have e (D : Set S) : g '' (N.f '' D) = M.f '' D := by
    rw [image_image,← mg]
    rfl
  have ca := iso.image g rfl
  rw [← core,e C] at ca
  rw [ha,← hb]
  have pe := e P
  generalize g '' (N.f '' P) = Q at pe B ca ⊢
  subst Q
  exact B.represents_height ca

end Teichmuller.Extremal
end
