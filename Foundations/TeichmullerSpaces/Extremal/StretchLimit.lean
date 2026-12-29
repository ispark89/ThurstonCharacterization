/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Deformation.FiberMinimum

@[expose] public section
open Surface Surface.FiniteType
/-! # Limits of stretching coefficients on a fixed base -/
open Surface Thurston Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Extremal
open Quasiconformal.Tensor
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}
  {M N : MarkedRiemannSurface S P} {K : ℝ} {C : Set S}
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic

/-- The base stays fixed. Each approximating coefficient solves the change
of marking to a stretch endpoint within t n of M. The limit coefficient
is in the marked fiber of M. -/
def StretchLimit (M N : MarkedRiemannSurface S P) (μ : Ball N.X) : Prop :=
  projection (integration (N.remark ∅)) P μ = TeichmullerSpace.mk M ∧
  ∃ (a : ℕ → Ball N.X) (t : ℕ → ℝ), Tendsto t atTop (𝓝 1) ∧
    (∀ p : Param N.X, ∀ᵐ z : ℂ, Tendsto (fun n => (a n).val p z) atTop (𝓝 (μ.val p z))) ∧
    ∀ n, ∃ A C K, StrebelDirection N A C K ∧ Solves (a n) (N.f.symm.trans A.f) ∧
      ‖(a n).val‖ ≤ (K-1)/(K+1) ∧ RepresentsQC M A (t n)

variable {μ : Ball N.X}

theorem StretchLimit.approximable (h : StretchLimit M N μ) : StrebelApprox M N := by
  intro u hu
  obtain ⟨_,_,_,lim,_,all⟩ := h
  obtain ⟨n,lt⟩ := (lim.eventually (gt_mem_nhds hu)).exists
  obtain ⟨A,C,K,d,_,_,f⟩ := all n
  have r : RepresentsQC N N 1 := represents_of_equivalent (TeichmullerSpace.mk_eq_mk.mp rfl)
  exact ⟨A,N,C,K,f.mono (le_of_lt lt),r.mono hu.le,d⟩

variable [CompactSpace S]

/-- Compare each fixed competitor with the approximants before taking a
limit. We need neither convergence of K n nor L∞ convergence. -/
private theorem competitor_bound [HasStraightening S] (h : StretchLimit M N μ)
    (fin : P.Finite) (neg : Negative S P) {J : ℝ} (f : RepresentsQC M N J) :
    (1+‖μ.val‖)/(1-‖μ.val‖) ≤ J := by
  obtain ⟨_,a,t,lim,conv,all⟩ := h
  have jp := f.one_le
  have d : 0 < J+1 := by linarith
  have kn := div_nonneg (sub_nonneg.mpr jp) d.le
  have est (n : ℕ) : ‖(a n).val‖ * (t n * J + 1) ≤ t n * J - 1 := by
    obtain ⟨A,C,K,hk,_,bd,q⟩ := all n
    have r := hk.realizes fin neg
    have low := (q.symm.trans f).inf_le
    rw [(r.optimal fin neg).2.1] at low
    have pos : 0 < K+1 := by linarith [r.1.one_le]
    have v := (le_div_iff₀ pos).mp bd
    have small : ‖(a n).val‖ < 1 := (a n).property.2
    nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr small.le)]
  have bd : ‖μ.val‖ ≤ (J-1)/(J+1) := by
    apply (BoundedContinuousFunction.norm_le kn).mpr
    intro p
    apply Lp.norm_le_of_ae_bound_top kn
    filter_upwards [conv p,ae_all_iff.mpr (fun n =>
      Surface.Beltrami.ae_bound ((a n).val p))] with z l b
    apply (le_div_iff₀ d).mpr
    have tJ : Tendsto (fun n => t n * J) atTop (𝓝 J) := by
      simpa only [one_mul] using lim.mul_const J
    apply le_of_tendsto_of_tendsto (l.norm.mul (tJ.add_const 1)) (tJ.sub_const 1)
    refine Eventually.of_forall fun n => ?_
    obtain ⟨_,_,_,_,_,_,q⟩ := all n
    have tp : 0 < t n := zero_lt_one.trans_le q.one_le
    have j : 0 < J := zero_lt_one.trans_le jp
    exact (mul_le_mul_of_nonneg_right ((b n).trans ((a n).val.norm_coe_le_norm p))
      (show 0 ≤ t n * J + 1 by positivity)).trans (est n)
  apply (div_le_iff₀ (sub_pos.mpr μ.property.2)).mpr
  nlinarith [(le_div_iff₀ d).mp bd]

/-- The limiting tensor attains the least geometric distortion and the
least norm in its entire marked fiber. -/
theorem StretchLimit.norm_eq [HasStraightening S] (h : StretchLimit M N μ)
    (fin : P.Finite) (neg : Negative S P) :
    qcInf M N = (1+‖μ.val‖)/(1-‖μ.val‖) ∧
      ∀ ν : Ball N.X, projection (integration (N.remark ∅)) P ν = TeichmullerSpace.mk M →
        ‖μ.val‖ ≤ ‖ν.val‖ := by
  have f := (representative_of_fiber (N := N) _ h.1).symm
  refine ⟨le_antisymm f.inf_le (le_csInf ⟨_,f⟩ fun _ e => competitor_bound h fin neg e),?_⟩
  intro ν e
  have b := competitor_bound h fin neg (representative_of_fiber (N := N) _ e).symm
  have a := (div_le_div_iff₀ (sub_pos.mpr μ.property.2) (sub_pos.mpr ν.property.2)).mp b
  nlinarith

theorem StretchLimit.forward [HasStraightening S] (h : StretchLimit M N μ)
    (fin : P.Finite) (neg : Negative S P) : ForwardSharp M N := by
  unfold ForwardSharp
  rw [ite_eq_left neg]
  have w := (h.approximable.sharpness fin neg).2
  rw [(h.norm_eq fin neg).1] at w
  exact ⟨_,(representative_of_fiber (N := N) _ h.1).symm,w⟩

theorem StretchLimit.extremal [HasStraightening S] (h : StretchLimit M N μ)
    (fin : P.Finite) (neg : Negative S P) : HeightExtremalPair M N := by
  have f := h.forward fin neg
  unfold ForwardSharp at f
  rw [ite_eq_left neg] at f
  obtain ⟨_,a,w⟩ := f
  exact extremal_negative_of_forward fin neg a w

end Teichmuller.Extremal
end
