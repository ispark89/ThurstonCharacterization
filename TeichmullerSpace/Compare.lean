/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.RelTransport
public import TeichmullerSpace.StandardSphere
public import TeichmullerSpace.GlobalDegree
public import TeichmullerSpace.Rigidity

@[expose] public section
/-! # Comparing oriented reference surfaces

The definition of a topological equivalence uses only positive homeomorphisms,
the relative isotopy and the commuting diagram. Equality of the local degrees
is a consequence of the topological power model.
-/
open Surface Set Filter Topology

namespace Thurston
variable {S T U : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
  [ChartedSpace Plane S] [ChartedSpace Plane T] [ChartedSpace Plane U]

/-- The coordinate test for a positive homeomorphism of reference surfaces. -/
def Positive (u : S ≃ₜ T) : Prop :=
  ∀ a ∈ atlas Plane S, ∀ b ∈ atlas Plane T, ∀ x ∈ a.source, u x ∈ b.source →
    SameOrientation x (toC ∘ a) (toC ∘ b ∘ u)

namespace Positive
variable {u : S ≃ₜ T} {v : T ≃ₜ U}

theorem symm (h : Positive u) : Positive u.symm := by
  intro a ha b hb x ax bx
  have t := h b hb a ha (u.symm x) bx (by rwa [u.apply_symm_apply])
  refine (t.symm.chart u.symm.toOpenPartialHomeomorph (q := x) trivial rfl).congr ?_ .rfl
  exact Eventually.of_forall fun z => congrArg (toC ∘ a) (u.apply_symm_apply z)

theorem trans (h : Positive u) (g : Positive v) : Positive (u.trans v) := by
  intro a ha c hc x ax cx
  let b := chartAt Plane (u x)
  have hb : b ∈ atlas Plane T := chart_mem_atlas _ _
  have bx : u x ∈ b.source := mem_chart_source _ _
  exact (h a ha b hb x ax bx).trans
    ((g b hb c hc (u x) bx cx).chart u.toOpenPartialHomeomorph (q := x) trivial rfl)

theorem pull (h : Positive u) (c : OpenPartialHomeomorph T ℂ) (hc : OrientedChart c) :
    OrientedChart (u.toOpenPartialHomeomorph.trans c) := by
  apply (orientedChart_iff _).mpr
  intro a ha x ax cx
  let b := chartAt Plane (u x)
  have hb : b ∈ atlas Plane T := chart_mem_atlas _ _
  have bx : u x ∈ b.source := mem_chart_source _ _
  have t := (orientedChart_iff _).mp hc b hb (u x) bx cx.2
  exact (h a ha b hb x ax bx).trans
    (t.chart u.toOpenPartialHomeomorph (q := x) trivial rfl)

open Sphere
open scoped Thurston.Sphere

theorem of_marking {a : S ≃ₜ Y} (ha : PositiveMarking a) : Positive a := by
  rintro k hk _ ⟨b, hb, rfl⟩ x kx bx
  have t := (marking_iff _).mp ha.oriented b hb
  refine ((orientedChart_iff _).mp t k hk x kx ⟨trivial, bx.1⟩).congr .rfl ?_
  exact Eventually.of_forall fun z => (frame.symm_apply_apply (b (a z))).symm

theorem marking {a : S ≃ₜ Y} (ha : Positive a) : PositiveMarking a :=
  ha.pull south (oriented (show south ∈ atlas ℂ Y from Or.inl rfl))

end Positive

theorem PowerModel.change_coordinates {f : S → S} {g : T → T} {x : S} {n : ℕ}
    {a b : S ≃ₜ T} (ha : Positive a) (hb : Positive b)
    (sq : ∀ z, g (b z) = a (f z)) (hg : PowerModel g (b x) n) : PowerModel f x n := by
  obtain ⟨hn, u, v, ou, ov, ux, vx, uz, vz, near⟩ := hg
  rw [sq] at vx vz
  refine ⟨hn, b.toOpenPartialHomeomorph.trans u, a.toOpenPartialHomeomorph.trans v,
    hb.pull u ou, ha.pull v ov, ⟨trivial, ux⟩, ⟨trivial, vx⟩, uz, vz, ?_⟩
  filter_upwards [b.continuous.continuousAt.eventually near] with z hz
  rw [sq] at hz
  exact ⟨⟨trivial, hz.1⟩, ⟨trivial, hz.2.1⟩, hz.2.2⟩

/-- A witness of Thurston equivalence with ordered source and target
homeomorphisms. The marked set in the isotopy is the exact postcritical set. -/
structure ThurstonEquiv (F : ThurstonMap S) (G : ThurstonMap T) where
  a : S ≃ₜ T
  b : S ≃ₜ T
  posA : Positive a
  posB : Positive b
  iso : SurfaceIsotopicRel b.toContinuousMap a.toContinuousMap F.P
  square : ∀ x, G.f (b x) = a (F.f x)

namespace ThurstonEquiv
variable {F : ThurstonMap S} {G : ThurstonMap T} (D : ThurstonEquiv F G)

theorem agree : Set.EqOn D.a D.b F.P := fun _ hx => (eqOn_of_isotopic D.iso hx).symm

theorem localDegree (x : S) : G.localDegree (D.b x) = F.localDegree x :=
  (PowerModel.change_coordinates D.posA D.posB D.square (G.model (D.b x))).unique (F.model x)

include D in
theorem degree : F.degree = G.degree := by
  classical
  let z := F.sphere.some.symm (0 : ℂ)
  rw [← F.degree_formula z, ← G.degree_formula (D.a z)]
  apply Finset.sum_bij (fun x _ => D.b x)
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact (D.square x).trans (congrArg D.a (show F.f x = z from hx))
  · exact fun _ _ _ _ he => D.b.injective he
  · intro y hy
    obtain ⟨x, rfl⟩ := D.b.surjective y
    rw [Set.Finite.mem_toFinset] at hy
    exact ⟨x, (F.fiber_finite z).mem_toFinset.mpr (D.a.injective ((D.square x).symm.trans hy)), rfl⟩
  · exact fun x _ => (D.localDegree x).symm

end ThurstonEquiv
end Thurston
