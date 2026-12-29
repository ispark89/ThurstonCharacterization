/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Extremal.StrebelDirection

@[expose] public section
open Teichmuller.Extremal Surface Surface.FiniteType
/-! # Minimizing the Beltrami norm in a marked fiber

This comparison is local to the fiber under consideration. Neither
surjectivity of the global projection nor the extremal map theorem is used. -/
open Surface Thurston Set
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Deformation
open Quasiconformal.Tensor
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N : MarkedRiemannSurface S P} {K : ℝ} {C : Set S}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

/-- A solution with exactly the given marking identifies its marked fiber
for any choice of the surface integration operator. -/
theorem _root_.Quasiconformal.Tensor.projection_of_solution (I : Integration (N.remark ∅))
    {μ : Ball N.X} (s : Solves μ (N.f.symm.trans M.f)) :
    projection I P μ = TeichmullerSpace.mk M := by
  let g := N.f.symm.trans (I.deform μ).f
  let u := N.f.symm.trans M.f
  have t : Solves μ g := I.solves μ
  refine TeichmullerSpace.mk_eq_mk.mpr ⟨g.symm.trans u,transition s t,transition t s,?_⟩
  change SurfaceIsotopicRel ((I.deform μ).f.trans (g.symm.trans u)).toContinuousMap
    M.f.toContinuousMap P
  have e : (I.deform μ).f.trans (g.symm.trans u) = M.f := by
    ext1 x
    change M.f (N.f.symm (N.f ((I.deform μ).f.symm ((I.deform μ).f x)))) = _
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  rw [e]
  exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => M.f.isHomeomorph⟩

/-- A coefficient in a specified fiber gives a competitor having its
analytic dilatation bound. -/
theorem _root_.Quasiconformal.Tensor.representative_of_fiber (I : Integration (N.remark ∅))
    {μ : Ball N.X} (h : projection I P μ = TeichmullerSpace.mk M) :
    RepresentsQC N M ((1+‖μ.val‖)/(1-‖μ.val‖)) := by
  let R := (I.deform μ).remark P
  let g := N.f.symm.trans R.f
  have sol : Solves μ g := I.solves μ
  have e : N.f.trans g = R.f := by ext x; simp [g]
  have q : RepresentsQC N R ((1+‖μ.val‖)/(1-‖μ.val‖)) := by
    refine ⟨g,sol.ring,?_,?_⟩
    · rw [e]; exact R.orientation
    · rw [e]; exact ⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => R.f.isHomeomorph⟩
  have r : RepresentsQC R M 1 := represents_of_equivalent (TeichmullerSpace.mk_eq_mk.mp h)
  simpa only [mul_one] using q.trans r

/-- A lower bound on fiber norms valid for arbitrary endpoints with a
nonempty fiber, without assuming existence of any optimal map. -/
theorem _root_.Quasiconformal.Tensor.fiber_norm_lower (I : Integration (N.remark ∅))
    {μ : Ball N.X} (h : projection I P μ = TeichmullerSpace.mk M) :
    (qcInf M N - 1)/(qcInf M N + 1) ≤ ‖μ.val‖ := by
  have f := (representative_of_fiber (N := N) I h).symm
  have d : 0 < qcInf M N + 1 := by linarith [f.one_le_inf]
  have t : ‖μ.val‖ < 1 := μ.property.2
  have b := (le_div_iff₀ (sub_pos.mpr t)).mp f.inf_le
  apply (div_le_iff₀ d).mpr
  nlinarith

variable [CompactSpace S]

/-- The stretching coefficient is norm minimizing in its full fiber,
not just in the class of deformations supported on one cylinder. -/
theorem _root_.Teichmuller.Extremal.StrebelDirection.fiber_minimum [HasStraightening S] (h : StrebelDirection N M C K)
    (fin : P.Finite) (neg : Negative S P) (I : Integration (N.remark ∅)) :
    ∃ μ : Ball N.X, Solves μ (N.f.symm.trans M.f) ∧
      projection I P μ = TeichmullerSpace.mk M ∧ ‖μ.val‖ = (K-1)/(K+1) ∧
      ∀ ν : Ball N.X, projection I P ν = TeichmullerSpace.mk M → ‖μ.val‖ ≤ ‖ν.val‖ := by
  have opt := ((h.realizes fin neg).optimal fin neg).2.1
  obtain ⟨_,_,_,_,_,_,_,μ,bd,s,_⟩ := h
  have mem := projection_of_solution (M := M) (N := N) I s
  have lo (ν : Ball N.X) (e : projection I P ν = TeichmullerSpace.mk M) :
      (K-1)/(K+1) ≤ ‖ν.val‖ := by
    rw [← opt]
    exact fiber_norm_lower (N := N) I e
  exact ⟨μ,s,mem,le_antisymm bd (lo μ mem),fun ν e => bd.trans (lo ν e)⟩

theorem strebel_fiber_minimum [HasStraightening S] (N : MarkedRiemannSurface S P)
    (fin : P.Finite) (neg : Negative S P) (hc : Essential P C) (kp : 1 ≤ K) :
    ∃ M, Realizes M N C K ∧ HeightExtremalPair M N ∧
      IsLeast {r : ℝ | ∃ μ : Ball N.X, projection (integration (N.remark ∅)) P μ =
        TeichmullerSpace.mk M ∧ r = ‖μ.val‖} ((K-1)/(K+1)) := by
  obtain ⟨M,h,r,_,_,_,_,ext⟩ := strebel_extremal N fin neg hc kp
  obtain ⟨μ,_,p,e,min⟩ := h.fiber_minimum fin neg (integration _)
  refine ⟨M,r,ext,⟨μ,p,e.symm⟩,?_⟩
  rintro _ ⟨ν,f,rfl⟩
  exact e.ge.trans (min ν f)

end Teichmuller.Deformation
end
