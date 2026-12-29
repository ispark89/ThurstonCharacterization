/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.FinitePolar
public import Foundations.TeichmullerSpaces.Extremal.AllCoreBounds
public import Foundations.TeichmullerSpaces.Extremal.UniversalTransfer

@[expose] public section
open Teichmuller.Extremal Teichmuller.Foliations
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Surface
open FiniteType Quasiconformal.Tensor
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N : MarkedRiemannSurface S P} {K : ℝ}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

namespace FiniteType
variable [CompactSpace S] {I : Integration (N.remark ∅)}
local notation "H(" U "," V ")" => cylinderHeight (TeichmullerSpace.mk U) V true

/-- A single extra puncture suffices even for the unmarked torus. -/
theorem PolarParametrization.transfer [HasStraightening S] (A : PolarParametrization N I)
    (fin : P.Finite) (ne : ¬ TeichEquivalent M N) (R T : MarkedRiemannSurface S P) :
    HeightTransfer R T := by
  obtain ⟨g,hg,dim⟩ := A.type_of_distinct M ne
  refine height_transfer_aux fin ?_ R T
  intro x
  have fi := fin.insert x
  have pos : 0 < (insert x P).ncard := (ncard_pos fi).mpr ⟨x,mem_insert _ _⟩
  have sub := ncard_le_ncard (subset_insert x P) fi
  have neg : Negative S (insert x P) :=
    .inr ⟨g,hg,by unfold IsHyperbolicType; omega⟩
  intro C hc f g sf sg iso h
  exact core_isotopy_negative fi neg (N.remark (insert x P)) hc sf sg iso h

/-- The K-fold enlarged strip is an actual test cylinder at the new endpoint. -/
theorem _root_.Teichmuller.Extremal.StrebelDirection.test_strip {C : Set S} (d : StrebelDirection N M C K)
    (fin : P.Finite) :
    Essential P C ∧ 0 < H(N,C) ∧ RepresentsCylinder M C true (K * H(N,C)) := by
  obtain ⟨kp,hc,A,q,mx,ca,full,μ,_,sol,const⟩ := d
  obtain ⟨B,hb,cb⟩ := stretch_cylinder A kp sol const
  let g := N.f.symm.trans M.f
  have comp (D : Set S) : g '' (N.f '' D) = M.f '' D := by
    rw [image_image,show (fun x => g (N.f x)) = M.f from by ext x; simp [g]]
  have iso := ca.image g rfl
  rw [← cb,comp C] at iso
  rw [finite_single_height N C fin q A mx ca full,← hb]
  refine ⟨hc,div_pos A.hpos A.cpos,?_⟩
  have p := comp P
  generalize g '' (N.f '' P) = Q at p B iso ⊢
  subst Q
  exact B.represents_height iso

/-- A competitor of distortion t for the moving endpoint loses at most a
factor s > t. Choose 1 < t < s < K/k to certify each strict test k < K. -/
theorem PolarParametrization.height [HasStraightening S] (A : PolarParametrization N I)
    (realize : MF.Realization (N.f '' P) (MF.space (N.f '' P)))
    (fin : P.Finite) (ne : ¬ TeichEquivalent M N)
    {q : QuadraticDifferential (N.f '' P)} {μ : Ball N.X}
    (nz : ∃ z, z ∉ q.zeroLocus) (kp : 1 < K) (dir : TensorOf q ((K-1)/(K+1)) μ)
    (eq : projection I P μ = TeichmullerSpace.mk M) : HeightWitness M N K := by
  intro k hk gap
  have k0 := zero_lt_one.trans_le hk
  obtain ⟨s,hs,lt⟩ := exists_between ((one_lt_div k0).mpr gap)
  obtain ⟨t,ht,ts⟩ := exists_between hs
  obtain ⟨R,C,near,d⟩ := A.approximate realize fin nz kp dir eq t ht
  obtain ⟨hc,pos,test⟩ := d.test_strip fin
  obtain ⟨g,qc,_,iso⟩ := near.symm
  obtain ⟨l,h,bd⟩ := A.transfer fin ne R M g qc iso ts hc test
  have le : l ≤ H(M,C) := le_csSup (finite_height_bounded fin M hc) ⟨M,rfl,h⟩
  refine ⟨C,hc,pos,lt_of_mul_lt_mul_left ?_ (zero_lt_one.trans hs).le⟩
  calc
    _ = (s*k) * H(N,C) := (mul_assoc _ _ _).symm
    _ < K * H(N,C) := mul_lt_mul_of_pos_right ((lt_div_iff₀ k0).mp lt) pos
    _ ≤ s*l := bd
    _ ≤ _ := mul_le_mul_of_nonneg_left le (zero_lt_one.trans hs).le

/-- No estimate for a competitor and no norm minimization occurs in the
parametrization input. The cylinder tests recover the exact distortion. -/
theorem PolarParametrization.sharp [HasStraightening S] (A : PolarParametrization N I)
    (realize : MF.Realization (N.f '' P) (MF.space (N.f '' P)))
    (fin : P.Finite) (ne : ¬ TeichEquivalent M N) :
    ∃ (K : ℝ) (μ : Ball N.X), projection I P μ = TeichmullerSpace.mk M ∧
      ‖μ.val‖ ≤ (K-1)/(K+1) ∧ RepresentsQC M N K ∧ HeightWitness M N K ∧
      Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) = K := by
  obtain ⟨q,K,μ,nz,kp,dir,eq⟩ := A.onto M ne
  have w := A.height realize fin ne nz kp dir eq
  have sol : Solves μ (N.f.symm.trans (polarEnd N I μ).f) := I.solves μ
  have h : RepresentsQC N (polarEnd N I μ) K := by
    let g := N.f.symm.trans (polarEnd N I μ).f
    have e : N.f.trans g = (polarEnd N I μ).f := by ext x; simp [g]
    refine ⟨g,ring_of_stretch_bound (N := N) (M := polarEnd N I μ) kp.le sol dir.1,?_,?_⟩
    · rw [e]; exact (polarEnd N I μ).orientation
    · rw [e]
      exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => (polarEnd N I μ).f.isHomeomorph⟩
  have idr : RepresentsQC (polarEnd N I μ) M 1 :=
    represents_of_equivalent (TeichmullerSpace.mk_eq_mk.mp eq)
  have r : RepresentsQC M N K := by simpa only [mul_one] using (h.trans idr).symm
  exact ⟨K,μ,eq,dir.1,r,w,HeightTransfer.sharp (A.transfer fin ne M N) r w⟩

/-- Under the two hypotheses the coefficient is bounded in terms of cylinder heights. -/
theorem _root_.Quasiconformal.Tensor.optimal_lift [HasStraightening S] (fin : P.Finite) (_neg : Negative S P)
    (N M : MarkedRiemannSurface S P) (ne : ¬ TeichEquivalent M N)
    (I : Integration (N.remark ∅)) (A : PolarParametrization N I)
    (realize : MF.Realization (N.f '' P) (MF.space (N.f '' P))) :
    ∃ μ : Ball N.X, projection I P μ = TeichmullerSpace.mk M ∧
      ‖μ.val‖ ≤ (Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) - 1) /
        (Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) + 1) := by
  obtain ⟨K,μ,e,bd,_,_,eq⟩ := A.sharp realize fin ne
  rw [eq]
  exact ⟨μ,e,bd⟩

end FiniteType
end Surface
end
