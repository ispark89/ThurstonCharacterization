/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.RelTransport
public import TeichmullerSpace.Criterion

@[expose] public section
/-! # Change of reference sphere in a Thurston equivalence

The target homeomorphism a acts on marked surfaces by precomposition.
In the pullback diagram we precompose the source marking with b. The
isotopy relative to the marked set reconciles these choices on the quotient.
-/

open Surface
namespace Thurston

variable {S T : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
  [ConnectedSpace T] [ChartedSpace Plane T] [OrientedSurface T]
  {P : Set S} {Q : Set T}

namespace MarkingTransport

/-- Precompose the marking without changing the complex surface. -/
def rebase (a : S ≃ₜ T)
    (pos : ∀ c : OpenPartialHomeomorph T ℂ,
      OrientedChart c → OrientedChart (a.toOpenPartialHomeomorph.trans c))
    (P : Set S) (M : MarkedRiemannSurface T Q) : MarkedRiemannSurface S P where
  X := M.X
  topology := M.topology
  hausdorff := M.hausdorff
  secondCountable := M.secondCountable
  connected := M.connected
  charted := M.charted
  analytic := M.analytic
  f := by let := M.topology; exact a.trans M.f
  orientation := by
    let := M.topology
    let := M.charted
    apply (marking_iff _).mpr
    intro c hc
    rw [Homeomorph.trans_toOpenPartialHomeomorph, OpenPartialHomeomorph.trans_assoc]
    exact pos _ ((marking_iff M.f).mp M.orientation c hc)

theorem rebase_respects (a : S ≃ₜ T)
    (pos : ∀ c : OpenPartialHomeomorph T ℂ,
      OrientedChart c → OrientedChart (a.toOpenPartialHomeomorph.trans c))
    (pa : Set.MapsTo a P Q) {M N : MarkedRiemannSurface T Q}
    (h : TeichEquivalent M N) :
    TeichEquivalent (rebase a pos P M) (rebase a pos P N) := by
  obtain ⟨k, dk, di, hi⟩ := h
  let := M.topology
  let := N.topology
  exact ⟨k, dk, di, hi.precomposeHomeo a pa⟩

/-- On quotients, mapping the marked set into the target set is sufficient. -/
def pull (a : S ≃ₜ T)
    (pos : ∀ c : OpenPartialHomeomorph T ℂ,
      OrientedChart c → OrientedChart (a.toOpenPartialHomeomorph.trans c))
    (pa : Set.MapsTo a P Q) : TeichmullerSpace T Q → TeichmullerSpace S P :=
  Quotient.lift (fun M : MarkedRiemannSurface T Q => TeichmullerSpace.mk (rebase a pos P M))
    (fun _ _ h => TeichmullerSpace.mk_eq_mk.mpr (rebase_respects a pos pa h))

@[simp] theorem pull_mk (a : S ≃ₜ T)
    (pos : ∀ c : OpenPartialHomeomorph T ℂ,
      OrientedChart c → OrientedChart (a.toOpenPartialHomeomorph.trans c))
    (pa : Set.MapsTo a P Q) (M : MarkedRiemannSurface T Q) :
    pull a pos pa (TeichmullerSpace.mk M) = TeichmullerSpace.mk (rebase a pos P M) := rfl

theorem pull_symm_pull (a : S ≃ₜ T)
    (pos : ∀ c : OpenPartialHomeomorph T ℂ,
      OrientedChart c → OrientedChart (a.toOpenPartialHomeomorph.trans c))
    (inv : ∀ c : OpenPartialHomeomorph S ℂ,
      OrientedChart c → OrientedChart (a.symm.toOpenPartialHomeomorph.trans c))
    (pa : Set.MapsTo a P Q) (pi : Set.MapsTo a.symm Q P) (τ : TeichmullerSpace T Q) :
    pull a.symm inv pi (pull a pos pa τ) = τ := by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep (s := TeichSetoid T Q) τ
  change TeichmullerSpace.mk (rebase a.symm inv Q (rebase a pos P M)) = TeichmullerSpace.mk M
  apply TeichmullerSpace.mk_eq_mk.mpr
  let := M.topology
  let := M.charted
  let := (rebase a.symm inv Q (rebase a pos P M)).topology
  let := (rebase a.symm inv Q (rebase a pos P M)).charted
  refine ⟨Homeomorph.refl M.X, mdifferentiable_id, mdifferentiable_id, ?_⟩
  change SurfaceIsotopicRel (a.symm.trans (a.trans M.f)).toContinuousMap M.f.toContinuousMap Q
  have eq : a.symm.trans (a.trans M.f) = M.f := by
    ext x
    simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  rw [eq]
  exact ⟨ContinuousMap.HomotopyRel.refl M.f.toContinuousMap Q, fun _ => M.f.isHomeomorph⟩

/-- A change of reference identifying the marked sets gives inverse transports. -/
def equiv (a : S ≃ₜ T)
    (pos : ∀ c : OpenPartialHomeomorph T ℂ,
      OrientedChart c → OrientedChart (a.toOpenPartialHomeomorph.trans c))
    (inv : ∀ c : OpenPartialHomeomorph S ℂ,
      OrientedChart c → OrientedChart (a.symm.toOpenPartialHomeomorph.trans c))
    (pa : Set.MapsTo a P Q) (pi : Set.MapsTo a.symm Q P) :
    TeichmullerSpace T Q ≃ TeichmullerSpace S P where
  toFun := pull a pos pa
  invFun := pull a.symm inv pi
  left_inv := pull_symm_pull a pos inv pa pi
  right_inv := pull_symm_pull a.symm inv pos pi pa

theorem pair {f : S → S} {g : T → T} (a b : S ≃ₜ T)
    (pa : Set.MapsTo a P Q)
    (iso : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap P)
    (sq : ∀ x, g (b x) = a (f x))
    (pos : ∀ c : OpenPartialHomeomorph T ℂ,
      OrientedChart c → OrientedChart (a.toOpenPartialHomeomorph.trans c))
    {M N : MarkedRiemannSurface T Q} (h : PullbackPair g M N) :
    PullbackPair f (rebase a pos P M) (rebase a pos P N) := by
  let := M.topology
  let := N.topology
  obtain ⟨k, R, hi, dr, comm⟩ := h
  let := (rebase a pos P N).topology
  let := (rebase a pos P M).topology
  refine ⟨b.trans k, R, (iso.postcomp k).trans (hi.precomposeHomeo a pa), dr, ?_⟩
  intro x
  change R (k (b x)) = M.f (a (f x))
  rw [comm, sq]

end MarkingTransport

namespace ThurstonMap
open MarkingTransport
variable [CompactSpace S] [CompactSpace T]

/-- Commutation already holds for one-sided transport of marked sets. -/
theorem pull_sigma (F : ThurstonMap S) (G : ThurstonMap T) (a b : S ≃ₜ T)
    (ha : Set.MapsTo a F.P G.P)
    (iso : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P)
    (sq : ∀ x, G.f (b x) = a (F.f x))
    (pos : ∀ c : OpenPartialHomeomorph T ℂ,
      OrientedChart c → OrientedChart (a.toOpenPartialHomeomorph.trans c)) :
    ∀ τ, F.sigma (pull a pos ha τ) = pull a pos ha (G.sigma τ) := by
  intro τ
  obtain ⟨M, N, hM, hN, h⟩ := (G.sigma_graph τ (G.sigma τ)).mpr rfl
  apply (F.sigma_graph _ _).mp
  exact ⟨rebase a pos F.P M, rebase a pos F.P N, congrArg (pull a pos ha) hM,
    congrArg (pull a pos ha) hN, pair a b ha iso sq pos h⟩

/-- Thurston equivalent maps have conjugate pullback functions. -/
theorem sigma_equiv (F : ThurstonMap S) (G : ThurstonMap T) (a b : S ≃ₜ T)
    (pa : a '' F.P = G.P)
    (iso : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P)
    (sq : ∀ x, G.f (b x) = a (F.f x))
    (pos : ∀ c : OpenPartialHomeomorph T ℂ,
      OrientedChart c → OrientedChart (a.toOpenPartialHomeomorph.trans c))
    (inv : ∀ c : OpenPartialHomeomorph S ℂ,
      OrientedChart c → OrientedChart (a.symm.toOpenPartialHomeomorph.trans c)) :
    ∃ e : TeichmullerSpace T G.P ≃ TeichmullerSpace S F.P,
      ∀ τ, F.sigma (e τ) = e (G.sigma τ) := by
  have ha : Set.MapsTo a F.P G.P := by
    rw [← pa]
    exact Set.mapsTo_image _ _
  have hi : Set.MapsTo a.symm G.P F.P := by
    rw [← pa, a.image_eq_preimage_symm]
    exact fun _ hx => hx
  exact ⟨equiv a pos inv ha hi, F.pull_sigma G a b ha iso sq pos⟩

end ThurstonMap
end Thurston
