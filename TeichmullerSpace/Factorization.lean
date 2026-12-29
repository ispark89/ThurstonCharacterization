/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.Existence

@[expose] public section

/-! # The Thurston pullback factors through the fully punctured source -/
open Surface TeichmullerSpace
namespace Thurston.ThurstonMap

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] (F : ThurstonMap S)

omit [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [OrientedSurface S] in
/-- The full inverse image of the postcritical set is finite. -/
theorem preimage_finite : (F.f ⁻¹' F.P).Finite :=
  Set.Finite.preimage' (show F.P.Finite from F.pcf) fun y _ => F.fiber_finite y

/-- First pull the structure back with all preimages marked. -/
def FullGraph (τ : TeichmullerSpace S F.P) (υ : TeichmullerSpace S (F.f ⁻¹' F.P)) : Prop :=
  ∃ (M : MarkedRiemannSurface S F.P) (N : MarkedRiemannSurface S (F.f ⁻¹' F.P)),
    TeichmullerSpace.mk M = τ ∧ TeichmullerSpace.mk N = υ ∧ PullbackPair F.f (M.remark (F.f ⁻¹' F.P)) N

theorem full_total (τ : TeichmullerSpace S F.P) : ∃ υ, F.FullGraph τ υ := by
  obtain ⟨M, hM⟩ := Quotient.exists_rep (s := TeichSetoid S F.P) τ
  obtain ⟨N, hN⟩ := F.existsSource (M.remark (F.f ⁻¹' F.P))
  exact ⟨TeichmullerSpace.mk N, M, N, hM, rfl, hN⟩

variable [compS : CompactSpace S]

theorem full_singleValued {τ : TeichmullerSpace S F.P}
    {υ w : TeichmullerSpace S (F.f ⁻¹' F.P)}
    (h : F.FullGraph τ υ) (k : F.FullGraph τ w) : υ = w := by
  obtain ⟨A, B, hA, hB, p⟩ := h
  obtain ⟨C, E, hC, hE, q⟩ := k
  have eq : TeichEquivalent C A := mk_eq_mk.mp (hC.trans hA.symm)
  have t := PullbackPair.changeTargetOver (M := A) p eq F.liftsToPreimage
  have eq' := PullbackPair.uniqueSource F.fiber_finite t q
  exact hB.symm.trans ((mk_eq_mk.mpr eq').trans hE)

include compS in
theorem full_unique (τ : TeichmullerSpace S F.P) : ∃! υ, F.FullGraph τ υ := by
  obtain ⟨υ, h⟩ := F.full_total τ
  exact ⟨υ, h, fun _ k => F.full_singleValued k h⟩

noncomputable def fullPullback (τ : TeichmullerSpace S F.P) :
    TeichmullerSpace S (F.f ⁻¹' F.P) :=
  Classical.choose (F.full_unique τ).exists

theorem full_graph (τ : TeichmullerSpace S F.P) (υ : TeichmullerSpace S (F.f ⁻¹' F.P)) :
    F.FullGraph τ υ ↔ F.fullPullback τ = υ := by
  have h : F.FullGraph τ (F.fullPullback τ) := Classical.choose_spec (F.full_unique τ).exists
  exact ⟨F.full_singleValued h, fun e => e ▸ h⟩

/-- Forgetting the extra marked preimages recovers the original pullback. -/
theorem sigma_factorization :
    F.sigma = TeichmullerSpace.forget F.P_subset_preimage ∘ F.fullPullback := by
  funext τ
  obtain ⟨A, B, hA, hB, b, g, hb, hg, comm⟩ :=
    (F.full_graph τ (F.fullPullback τ)).mpr rfl
  let := B.topology
  apply (F.sigma_graph _ _).mp
  refine ⟨A, B.remark F.P, hA, ?_, b, g, hb.mono F.P_subset_preimage, hg, comm⟩
  rw [Function.comp_apply, ← hB, forget_mk]

end Thurston.ThurstonMap
