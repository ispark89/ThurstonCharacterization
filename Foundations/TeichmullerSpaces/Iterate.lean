/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace

@[expose] public section

/-! # Pullback along an iterate

Pull back actual marked complex structures successively. The source marking
of each square is the target marking of the next, so the composite square
commutes on the nose. This uses the pullback atlas construction from v3
without uniformization or any assertions about the Teichmüller metric.
-/
open Surface Thurston
open scoped Manifold
namespace Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]

/-- The target representative can be prescribed, including for m = 0. -/
theorem iterate_square (F : ThurstonMap S) (m : ℕ) (M : MarkedRiemannSurface S F.P) :
    ∃ N : MarkedRiemannSurface S F.P,
      TeichmullerSpace.mk N = F.sigma^[m] (TeichmullerSpace.mk M) ∧
      (letI := M.topology
       letI := M.charted
       letI := N.topology
       letI := N.charted
       ∃ g : N.X → M.X, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
         ∀ x, g (N.f x) = M.f (F.f^[m] x)) := by
  let := M.topology
  let := M.charted
  induction m with
  | zero => exact ⟨M, rfl, id, mdifferentiable_id, fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨N, hn, g, dg, comm⟩ := ih
    let := N.topology
    let := N.charted
    obtain ⟨A, h, dh, sq⟩ := F.pullStructure N F.P
    let := A.topology
    let := A.charted
    refine ⟨A, ?_, g ∘ h, dg.comp dh, ?_⟩
    · rw [Function.iterate_succ_apply', ← hn]
      apply Eq.symm
      apply (F.sigma_graph _ _).mp
      exact ⟨N, A, rfl, rfl, A.f, h,
        ⟨ContinuousMap.HomotopyRel.refl A.f.toContinuousMap F.P,
          fun _ => A.f.isHomeomorph⟩, dh, sq⟩
    · intro x
      rw [Function.comp_apply, sq, comm, Function.iterate_succ_apply]

/-- The graph of the iterated pullback is represented by the iterated map. -/
theorem iterate_graph (F : ThurstonMap S) (m : ℕ) (x : TeichmullerSpace S F.P) :
    PullbackRel (F.f^[m]) x (F.sigma^[m] x) := by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep (s := TeichSetoid S F.P) x
  obtain ⟨N, hn, g, dg, comm⟩ := iterate_square F m M
  let := N.topology
  exact ⟨M, N, rfl, hn, N.f, g,
    ⟨ContinuousMap.HomotopyRel.refl N.f.toContinuousMap F.P,
      fun _ => N.f.isHomeomorph⟩, dg, comm⟩

end Surface
