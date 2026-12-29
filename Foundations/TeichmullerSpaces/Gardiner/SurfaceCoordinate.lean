/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.IntrinsicIntegration
public import Foundations.Quasiconformal.Tensor.SurfaceIntegration
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FiniteZeros19

@[expose] public section
open Set Filter Topology MeasureTheory Surface Surface.FiniteType
open Quasiconformal.Tensor Surface.SphereQuadratic
open scoped Manifold ContDiff BigOperators ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N : MarkedRiemannSurface S P}

variable [CompactSpace S]

/-- Marked deformation on the full tangent space, using the open ball near zero. -/
def deformation (M : MarkedRiemannSurface S P) (η : tensors M.X) :
    MarkedRiemannSurface S P :=
  ((integration (M.remark ∅)).deform (asBall η)).remark P

def classMap (M : MarkedRiemannSurface S P) (η : tensors M.X) : TeichmullerSpace S P :=
  TeichmullerSpace.mk (deformation M η)

omit [CompactSpace S] in
theorem deformation_solves (M : MarkedRiemannSurface S P) (η : tensors M.X) :
    Solves (asBall η) (M.f.symm.trans (deformation M η).f) :=
  (integration (M.remark ∅)).solves _

omit [CompactSpace S] in
theorem classMap_zero (M : MarkedRiemannSurface S P) :
    classMap M 0 = TeichmullerSpace.mk M := by
  let R := deformation M 0
  let u := M.f.symm.trans R.f
  have e : M.f.trans u = R.f := by
    ext1 x
    exact congrArg R.f (M.f.symm_apply_apply x)
  have pos : IsOrientationPreservingMarking (M.f.trans u) := e.symm ▸ R.orientation
  have qc : RingQC 1 u := by
    have h : (asBall (0 : tensors M.X)).val = 0 := asBall_val (by simp)
    simpa only [h,norm_zero,add_zero,sub_zero,div_one] using (deformation_solves M 0).ring
  obtain ⟨a,b⟩ := qc.biholomorphic_one M.f M.orientation u pos
  symm
  apply TeichmullerSpace.mk_eq_mk.mpr
  refine ⟨u,a,b,?_⟩
  change SurfaceIsotopicRel (M.f.trans u).toContinuousMap R.f.toContinuousMap P
  rw [e]
  exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => R.f.isHomeomorph⟩


omit [CompactSpace S] in
theorem classMap_fiber (M : MarkedRiemannSurface S P) {η : tensors M.X}
    (small : ‖η‖ < 1) :
    classMap M η = classMap M 0 ↔ ∃ u : MarkedSolution M M, asTensor u.μ = η := by
  rw [classMap_zero]
  let R := deformation M η
  let v := M.f.symm.trans R.f
  have vs : Solves (asBall η) v := deformation_solves M η
  constructor
  · intro h
    obtain ⟨u,hu⟩ := markedSolution_of_equivalent_deformation (M := M) R (asBall η)
      vs (TeichmullerSpace.mk_eq_mk.mp h)
    exact ⟨u,by rw [hu]; exact Subtype.ext (asBall_val small)⟩
  · rintro ⟨u,rfl⟩
    rw [asBall_asTensor] at vs
    apply TeichmullerSpace.mk_eq_mk.mpr
    refine ⟨v.symm.trans u.h,transition u.solves vs,transition vs u.solves,?_⟩
    have e : R.f.trans (v.symm.trans u.h) = M.f.trans u.h := by
      ext1 x
      exact congrArg (fun y => u.h (M.f y)) (R.f.symm_apply_apply x)
    change SurfaceIsotopicRel (R.f.trans (v.symm.trans u.h)).toContinuousMap M.f.toContinuousMap P
    rw [e]
    exact u.iso

/-- A coordinate separating the base class on a small coefficient ball
automatically has the required geometric zero fiber. -/
def SeparatesBase {V : Type*} (M : MarkedRiemannSurface S P) (c : TeichmullerSpace S P → V) :=
  ∀ᶠ η in 𝓝 (0 : tensors M.X), c (classMap M η) = c (TeichmullerSpace.mk M) →
    classMap M η = TeichmullerSpace.mk M


theorem existence_of_class_coordinate (fin : P.Finite) (neg : Negative S P) (A : PreferredPacking M.X) (cover : A.Covers) :
    let B := M.f '' P
    letI : Finite B := fin.image M.f
    letI := Jets.group A cover B
    letI := Jets.normed A cover B
    letI : TopologicalSpace (Jets.space B) := (Jets.group A cover B).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : Module ℝ (Jets.space B) := (NormedSpace.complexToReal (E := Jets.space B)).toModule
    ∀ (c : TeichmullerSpace S P → (Jets.space B →L[ℝ] ℝ))
      (L : tensors M.X →L[ℝ] (Jets.space B →L[ℝ] ℝ)),
    SeparatesBase M c → HasStrictFDerivAt (c ∘ classMap M) L 0 →
    (∀ η q, L η q = A.totalTest η (Jets.form q)) →
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  intro B c L sep d pair
  apply existence_of_intrinsic_coordinates (M := M) (N := N) fin neg A cover _ L d pair
  filter_upwards [sep] with η h e
  refine ⟨deformation M η,deformation_solves M η,TeichmullerSpace.mk_eq_mk.mp (h ?_)⟩
  simpa only [Function.comp_apply,classMap_zero] using e


open Teichmuller.Extremal

omit [CompactSpace S] in
theorem deformation_bound (M : MarkedRiemannSurface S P) (η : tensors M.X)
    (small : ‖η‖ < 1) :
    RepresentsQC M (deformation M η) ((1+‖η‖)/(1-‖η‖)) := by
  let R := deformation M η
  let u := M.f.symm.trans R.f
  have e : M.f.trans u = R.f := by
    ext1 x
    exact congrArg R.f (M.f.symm_apply_apply x)
  have q := (deformation_solves M η).ring
  rw [asBall_val small] at q
  refine ⟨u,q,?_,?_⟩
  · rw [e]; exact R.orientation
  · rw [e]
    exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => R.f.isHomeomorph⟩

omit [CompactSpace S] in
theorem lift_representative {K : ℝ} (rep : RepresentsQC M N K) :
    ∃ η : tensors M.X, ‖η‖ ≤ (K-1)/(K+1) ∧ classMap M η = TeichmullerSpace.mk N := by
  obtain ⟨u,q,pos,iso⟩ := rep
  obtain ⟨μ,b,sol⟩ := fixed_tensor_sharp M.f M.orientation u pos q
  refine ⟨asTensor μ,b,?_⟩
  let R := deformation M (asTensor μ)
  let v := M.f.symm.trans R.f
  have vs : Solves μ v := by
    have h := deformation_solves M (asTensor μ)
    rw [asBall_asTensor] at h
    exact h
  apply TeichmullerSpace.mk_eq_mk.mpr
  refine ⟨v.symm.trans u,transition sol vs,transition vs sol,?_⟩
  have e : R.f.trans (v.symm.trans u) = M.f.trans u := by
    ext1 x
    exact congrArg (fun y => u (M.f y)) (R.f.symm_apply_apply x)
  change SurfaceIsotopicRel (R.f.trans (v.symm.trans u)).toContinuousMap N.f.toContinuousMap P
  rw [e]
  exact iso


/-- Exact images of coefficient balls for the infimum distance. This
uses only approximation to the infimum, including in exceptional types. -/
theorem classMap_ball (M : MarkedRiemannSurface S P) (fin : P.Finite)
    (ft : Nonempty (S ≃ₜ OnePoint ℂ) ∨ ∃ g, HasTopologicalGenus S g)
    {r : ℝ} (hr : 0 < r) (rl : r < 1) :
    classMap M '' Metric.ball 0 r =
      {y | distance (TeichmullerSpace.mk M) y < Real.log ((1+r)/(1-r)) / 2} := by
  have rp : 0 < 1-r := sub_pos.mpr rl
  have kp : 0 < (1+r)/(1-r) := by positivity
  ext y
  constructor
  · rintro ⟨η,h,rfl⟩
    have a := mem_ball_zero_iff.mp h
    have u := a.trans rl
    have b := deformation_bound M η u
    change distance (TeichmullerSpace.mk M) (TeichmullerSpace.mk (deformation M η)) < _
    rw [distance_mk]
    apply div_lt_div_of_pos_right _ (by norm_num)
    apply Real.log_lt_log (zero_lt_one.trans_le b.one_le_inf)
    apply b.inf_le.trans_lt
    rw [div_lt_div_iff₀ (sub_pos.mpr u) rp]
    nlinarith
  · obtain ⟨N,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) y
    intro h
    change distance (TeichmullerSpace.mk M) (TeichmullerSpace.mk N) < _ at h
    rw [distance_mk,div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)] at h
    have ne := initial_qc_finite_type M N fin ft
    have a := (Real.log_lt_log_iff (zero_lt_one.trans_le ne.choose_spec.one_le_inf) kp).mp h
    obtain ⟨K,q,b⟩ := exists_lt_of_csInf_lt (s := {K | RepresentsQC M N K}) ne a
    obtain ⟨η,t,e⟩ := lift_representative q
    refine ⟨η,mem_ball_zero_iff.mpr (t.trans_lt ?_),e⟩
    have k := RepresentsQC.one_le q
    rw [lt_div_iff₀ rp] at b
    apply (div_lt_iff₀ (by linarith : 0 < K+1)).mpr
    nlinarith

end Teichmuller.Gardiner
end
