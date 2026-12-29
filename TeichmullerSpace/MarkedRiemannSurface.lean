/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Analysis.Complex.Basic
public import TeichmullerSpace.Surface

@[expose] public section

open Surface
open scoped Manifold ContDiff

universe u

def Surface.IsOrientationPreservingMarking {S X : Type u}
    [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace Plane S] [ChartedSpace ℂ X] (f : S ≃ₜ X) : Prop :=
  let e : ℂ ≃ₜ Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  ∀ c ∈ atlas Plane S, ∀ d ∈ atlas ℂ X,
    IsOrientationPreserving
      ((c.symm.trans f.toOpenPartialHomeomorph).trans (d.trans e.toOpenPartialHomeomorph))

structure MarkedRiemannSurface (S : Type u) (P : Set S)
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] where
  X : Type u
  [topology : TopologicalSpace X]
  [hausdorff : T2Space X]
  [secondCountable : SecondCountableTopology X]
  [connected : ConnectedSpace X]
  [charted : ChartedSpace ℂ X]
  [analytic : IsManifold 𝓘(ℂ) ω X]
  f : S ≃ₜ X
  orientation : IsOrientationPreservingMarking f

def HasTopologicalGenus (S : Type u) [TopologicalSpace S] (g : ℕ) : Prop :=
  ∃ p : S, Nonempty (Group.Abelianization (FundamentalGroup S p) ≃*
    Multiplicative (Fin (2 * g) → ℤ))

def IsHyperbolicType (g n : ℕ) : Prop := 2 < 2 * g + n

abbrev MarkedRiemannSurfaceOfFiniteType (S : Type u) (g n : ℕ) (P : Fin n ↪ S)
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
    (_hg : HasTopologicalGenus S g) :=
  MarkedRiemannSurface S (Set.range P)

def SurfaceIsotopicRel {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f g : ContinuousMap A B) (P : Set A) : Prop :=
  ∃ H : ContinuousMap.HomotopyRel f g P,
    ∀ t : unitInterval, IsHomeomorph (fun x : A => H (t, x))

def TeichEquivalent {S : Type u} {P : Set S}
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
    (M N : MarkedRiemannSurface S P) : Prop :=
  letI := M.topology
  letI := N.topology
  letI := M.charted
  letI := N.charted
  ∃ h : M.X ≃ₜ N.X,
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm ∧
    SurfaceIsotopicRel (M.f.trans h).toContinuousMap N.f.toContinuousMap P

section
variable {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] {P : Set A} {f g k : ContinuousMap A B}

theorem SurfaceIsotopicRel.postcomp (H : SurfaceIsotopicRel f g P) (e : B ≃ₜ C) :
    SurfaceIsotopicRel (e.toContinuousMap.comp f) (e.toContinuousMap.comp g) P := by
  obtain ⟨F, hF⟩ := H
  exact ⟨F.compContinuousMap e.toContinuousMap, fun t => e.isHomeomorph.comp (hF t)⟩

theorem SurfaceIsotopicRel.trans (H : SurfaceIsotopicRel f g P)
    (K : SurfaceIsotopicRel g k P) : SurfaceIsotopicRel f k P := by
  obtain ⟨F, hF⟩ := H
  obtain ⟨G, hG⟩ := K
  refine ⟨F.trans G, fun t => ?_⟩
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · simp only [ContinuousMap.HomotopyRel.trans_apply, dite_eq_left ht]
    exact hF ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩
  · simp only [ContinuousMap.HomotopyRel.trans_apply, dite_eq_right ht]
    exact hG ⟨2 * t - 1,
      unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.property.2⟩⟩
end

section
variable {S : Type u} {P : Set S}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {M N L : MarkedRiemannSurface S P}

theorem TeichEquivalent.refl (M : MarkedRiemannSurface S P) : TeichEquivalent M M := by
  let := M.topology
  let := M.charted
  exact ⟨Homeomorph.refl M.X, mdifferentiable_id, mdifferentiable_id,
    ContinuousMap.HomotopyRel.refl M.f.toContinuousMap P, fun _ => M.f.isHomeomorph⟩

theorem TeichEquivalent.symm (H : TeichEquivalent M N) : TeichEquivalent N M := by
  let := M.topology
  let := N.topology
  let := M.charted
  let := N.charted
  obtain ⟨h, dh, di, F⟩ := H
  refine ⟨h.symm, di, dh, ?_⟩
  have K := F.postcomp h.symm
  have he : h.symm.toContinuousMap.comp (M.f.trans h).toContinuousMap =
      M.f.toContinuousMap := by
    ext x
    exact h.symm_apply_apply (M.f x)
  rw [he] at K
  obtain ⟨G, hG⟩ := K
  exact ⟨G.symm, fun t => hG (unitInterval.symm t)⟩

theorem TeichEquivalent.trans (H : TeichEquivalent M N) (K : TeichEquivalent N L) :
    TeichEquivalent M L := by
  let := M.topology
  let := N.topology
  let := L.topology
  let := M.charted
  let := N.charted
  let := L.charted
  obtain ⟨h, dh, di, F⟩ := H
  obtain ⟨k, dk, dj, G⟩ := K
  exact ⟨h.trans k, dk.comp dh, di.comp dj, (F.postcomp k).trans G⟩

variable (S P)

def TeichSetoid : Setoid (MarkedRiemannSurface S P) where
  r := TeichEquivalent
  iseqv := ⟨TeichEquivalent.refl, TeichEquivalent.symm, TeichEquivalent.trans⟩

def TeichmullerSpace := Quotient (TeichSetoid S P)

variable {S P}

def TeichmullerSpace.mk (M : MarkedRiemannSurface S P) : TeichmullerSpace S P :=
  Quotient.mk (TeichSetoid S P) M

theorem TeichmullerSpace.mk_eq_mk :
    TeichmullerSpace.mk M = TeichmullerSpace.mk N ↔ TeichEquivalent M N := by
  change Quotient.mk (TeichSetoid S P) M = Quotient.mk (TeichSetoid S P) N ↔ _
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

end
