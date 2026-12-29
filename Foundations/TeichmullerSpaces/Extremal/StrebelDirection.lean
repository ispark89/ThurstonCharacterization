/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.ForwardTypes
public import Foundations.TeichmullerSpaces.Extremal.StrebelExtremal
public import Foundations.Quasiconformal.Tensor.StrebelTensor
public import Foundations.Quasiconformal.Tensor.StretchCylinder

@[expose] public section
open HyperbolicSurface.Representatives RiemannSurface.Flat Surface Surface.FiniteType
/-! # The marked endpoint of a one-cylinder deformation -/
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Extremal
open Quasiconformal.Tensor
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S] {P : Set S}
  {M N : MarkedRiemannSurface S P} {K : ℝ} {C : Set S}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

/-- Only flat and analytic data enter this condition. N is the base and
M the new surface. The coefficient stretches the *vertical* direction. -/
def StrebelDirection (N M : MarkedRiemannSurface S P) (C : Set S) (K : ℝ) : Prop :=
  1 ≤ K ∧ Essential P C ∧ ∃ (A : Cylinder (N.f '' P)) (q : QuadraticDifferential (N.f '' P)),
    (Presentation.charts N.X).Maximal q A ∧
    CurveIsotopic (N.f '' P) A.core (N.f '' C) ∧
    (Presentation.charts N.X).Almost (fun x => x ∈ A.region) ∧
    ∃ μ : Ball N.X, ‖μ.val‖ ≤ (K-1)/(K+1) ∧ Solves μ (N.f.symm.trans M.f) ∧
      ∀ (U : Set ℂ) (op : IsOpen U) (sub : U ⊆ strip A.h) (inj : InjOn A.g U),
        ∀ᵐ z : ℂ, z ∈ U → μ.val (cylinderParam A U op sub inj) z = -(((K-1)/(K+1):ℝ):ℂ)

omit [CompactSpace S] in
theorem ring_of_stretch_bound {μ : Ball N.X} {g : N.X ≃ₜ M.X}
    (hp : 1 ≤ K) (sol : Solves μ g) (bd : ‖μ.val‖ ≤ (K-1)/(K+1)) : RingQC K g := by
  have kp : 0 < K+1 := by linarith
  have lt : (K-1)/(K+1) < 1 := (div_lt_iff₀ kp).mpr (by linarith)
  have e : (1+(K-1)/(K+1))/(1-(K-1)/(K+1)) = K := by
    rw [div_eq_iff (sub_pos.mpr lt).ne']
    field_simp
    ring
  exact e ▸ sol.ring_of_norm_le bd lt

/-- Construct the second marked surface by integrating the coefficient
prescribed in the cylinder coordinate. -/
theorem strebel_direction_exists (N : MarkedRiemannSurface S P)
    (fin : P.Finite) (neg : Negative S P) (hc : Essential P C) (kp : 1 ≤ K) :
    ∃ M, StrebelDirection N M C K := by
  let := N.f.compactSpace
  let Γ : CurveSystem (N.f '' P) 1 :=
    ⟨one_pos,fun _ => N.f '' C,fun _ => hc.image N.f,
      fun i j ne => (ne (Subsingleton.elim i j)).elim,
      fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
  obtain ⟨q,⟨⟨_,A,_,_,info,_,all⟩,_⟩,_⟩ :=
    strebel_on_surface (fin.image N.f) (neg.image N.f) Γ (fun _ => 1) (fun _ => one_pos)
  have d : 0 < K+1 := by linarith
  have kn := div_nonneg (sub_nonneg.mpr kp) d.le
  have kl : (K-1)/(K+1) < 1 := (div_lt_iff₀ d).mpr (by linarith)
  obtain ⟨μ,bd,e⟩ := cylinder_tensor (fin.image N.f) q (A 0) (info 0).1.1 kn kl
  obtain ⟨R,s,_⟩ := Quasiconformal.surface_measurable_riemann_mapping (N.remark ∅) μ
  refine ⟨R.remark P,kp,hc,A 0,q,(info 0).1,(info 0).2.1,?_,μ,bd,s,e⟩
  apply (Presentation.charts N.X).almost_mono all
  rintro x ⟨i,hi⟩
  simpa [show i = 0 from Subsingleton.elim _ _] using hi

/-- Every endpoint constructed this way is calibrated by its original class. -/
theorem StrebelDirection.realizes [HasStraightening S] (h : StrebelDirection N M C K)
    (fin : P.Finite) (neg : Negative S P) : Realizes M N C K := by
  obtain ⟨kp,hc,A,q,mx,ca,full,μ,bd,s,e⟩ := h
  obtain ⟨B,hb,cb⟩ := stretch_cylinder A kp s e
  let g := N.f.symm.trans M.f
  have mg : N.f.trans g = M.f := by ext x; simp [g]
  exact realizes_of_expansion fin neg hc g mg (ring_of_stretch_bound (N := N) (M := M) kp s bd)
    A ca (single_cylinder_height N C fin (neg.image N.f) q A mx ca full) B hb cb


/-- A prescribed base, essential curve and factor yield a marked endpoint.
The *same* K is attained, certified by a single curve, and is the infimum
in each orientation. This does not prescribe M ahead of time. -/
theorem strebel_extremal [HasStraightening S] (N : MarkedRiemannSurface S P)
    (fin : P.Finite) (neg : Negative S P) (hc : Essential P C) (kp : 1 ≤ K) :
    ∃ M, StrebelDirection N M C K ∧ Realizes M N C K ∧
      (∀ J, LowerBound M N K J) ∧ qcInf M N = K ∧ qcInf N M = K ∧
      Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) = K ∧
      HeightExtremalPair M N := by
  obtain ⟨M,h⟩ := strebel_direction_exists N fin neg hc kp
  have r := h.realizes fin neg
  obtain ⟨low,minimal,d,e⟩ := r.optimal fin neg
  exact ⟨M,h,r,low,minimal,(qcInf_comm N M).trans minimal,d,e⟩

/-- A local density condition in analytic coordinates. It involves neither
optimal dilatations nor ratios of maximal heights. -/
def StrebelApprox (M N : MarkedRiemannSurface S P) : Prop :=
  ∀ t : ℝ, 1 < t → ∃ M' N' C K, RepresentsQC M M' t ∧ RepresentsQC N N' t ∧
    StrebelDirection N' M' C K

theorem StrebelApprox.approximable [HasStraightening S] (h : StrebelApprox M N)
    (fin : P.Finite) (neg : Negative S P) : Approximable M N := by
  intro t ht
  obtain ⟨A,B,D,L,f,g,s⟩ := h t ht
  exact ⟨A,B,f,g,(s.realizes fin neg).matched⟩

/-- Sharpness under approximation, before proving that the infimum is attained. -/
theorem StrebelApprox.sharpness [HasStraightening S] (h : StrebelApprox M N)
    (fin : P.Finite) (neg : Negative S P) :
    Real.exp (2 * heightDistance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N)) = qcInf M N ∧
      HeightWitness M N (qcInf M N) := by
  have a := h.approximable fin neg
  exact ⟨a.infimum fin neg,a.witness fin neg⟩

/-- The forward input for a specified pair follows from analytic approximation
and compactness of its bounded families of representatives. -/
theorem StrebelApprox.forward [HasStraightening S] (h : StrebelApprox M N)
    (fin : P.Finite) (neg : Negative S P)
    (cp : ∀ J, IsCompact (Representatives M N J)) : ForwardSharp M N := by
  unfold ForwardSharp
  rw [ite_eq_left neg]
  obtain ⟨_,e⟩ := (h.approximable fin neg).exists_qc
  obtain ⟨L,f,m⟩ := attainment_of_compact e fun J _ => cp J
  have eq : qcInf M N = L := le_antisymm f.inf_le (le_csInf ⟨L,f⟩ fun _ g => m _ g)
  exact ⟨L,f,eq ▸ (h.sharpness fin neg).2⟩

theorem StrebelApprox.extremal [HasStraightening S] (h : StrebelApprox M N)
    (fin : P.Finite) (neg : Negative S P)
    (cp : ∀ J, IsCompact (Representatives M N J)) : HeightExtremalPair M N :=
  (h.approximable fin neg).extremal fin neg cp

end Teichmuller.Extremal
end
