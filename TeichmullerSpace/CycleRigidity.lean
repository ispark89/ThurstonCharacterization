/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.NormalForm

@[expose] public section
/-! # Rigidity for a totally invariant point and a ramified two-cycle

This algebraic argument uses neither a metric on Teichmüller space nor an
assumption of uniqueness of a fixed point.
-/
open Surface Set
open scoped Manifold OnePoint
namespace Thurston
open Sphere
open scoped Thurston.Sphere

theorem MobiusConjugate.symm {R T : Y → Y} (h : MobiusConjugate R T) :
    MobiusConjugate T R := by
  obtain ⟨a, ha, eq⟩ := h
  refine ⟨a.symm, automorphism_rational (inverse_holomorphic ha.mdifferentiable), ?_⟩
  intro z
  apply a.injective
  rw [a.apply_symm_apply, eq, a.apply_symm_apply]

theorem MobiusConjugate.trans {R T U : Y → Y} (h : MobiusConjugate R T)
    (k : MobiusConjugate T U) : MobiusConjugate R U := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := k
  refine ⟨a.trans b, automorphism_rational (h := a.trans b)
    (hb.mdifferentiable.comp ha.mdifferentiable), ?_⟩
  intro z
  rw [Homeomorph.trans_apply, ea, eb, Homeomorph.trans_apply]

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S] {F : ThurstonMap S}
  {p x y : S}

/-- A totally invariant point p, and x ↔ y with x the only preimage of y.
Other critical points are not excluded by definition. -/
structure TwoCycle (F : ThurstonMap S) (p x y : S) : Prop where
  px : p ≠ x
  py : p ≠ y
  xy : x ≠ y
  mp : p ∈ F.P
  mx : x ∈ F.P
  my : y ∈ F.P
  total : ∀ z, F.f z = p ↔ z = p
  ramified : ∀ z, F.f z = y ↔ z = x
  back : F.f y = x

theorem TwoCycle.normal_form (portrait : TwoCycle F p x y) {R : Y → Y}
    (h : Realizes F R) : MobiusConjugate R (cycleMap (F.f ⁻¹' {x}).ncard) := by
  obtain ⟨a, b, _, _, r, iso, sq⟩ := h
  obtain ⟨t, dt, tp, tx, ty⟩ := Sphere.normalize (a.injective.ne portrait.px)
    (a.injective.ne portrait.py) (a.injective.ne portrait.xy)
  let T := t ∘ R ∘ t.symm
  let A := a.trans t
  let B := b.trans t
  have dT : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T :=
    dt.comp (r.mdifferentiable.comp (inverse_holomorphic dt))
  have comm (z : S) : T (B z) = A (F.f z) := by
    simp only [T, B, A, Function.comp_apply, Homeomorph.trans_apply, t.symm_apply_apply, sq]
  have ab (z : S) (hz : z ∈ F.P) : B z = A z := congrArg t (eqOn_of_isotopic iso hz)
  have inf (z : Y) : T z = ∞ ↔ z = ∞ := by
    obtain ⟨s, rfl⟩ := B.surjective z
    rw [comm, ← show A p = ∞ from tp]
    conv_rhs => rw [← ab p portrait.mp]
    exact (A.injective.eq_iff).trans ((portrait.total _).trans B.injective.eq_iff.symm)
  have ram (z : Y) : T z = ((1 : ℂ) : Y) ↔ z = ((0 : ℂ) : Y) := by
    obtain ⟨s, rfl⟩ := B.surjective z
    rw [comm, ← show A y = ((1 : ℂ) : Y) from ty,
      ← show B x = ((0 : ℂ) : Y) from (ab x portrait.mx).trans tx]
    exact (A.injective.eq_iff).trans ((portrait.ramified _).trans B.injective.eq_iff.symm)
  have back : T ((1 : ℂ) : Y) = ((0 : ℂ) : Y) := by
    rw [← show B y = ((1 : ℂ) : Y) from (ab y portrait.my).trans ty, comm, portrait.back]
    exact tx
  have bij : Set.BijOn B (F.f ⁻¹' {x}) (T ⁻¹' {((0 : ℂ) : Y)}) := by
    refine ⟨fun z hz => (comm z).trans ((congrArg A (show F.f z = x from hz)).trans tx),
      B.injective.injOn, ?_⟩
    intro z hz
    obtain ⟨s, rfl⟩ := B.surjective z
    exact ⟨s, A.injective ((comm s).symm.trans ((show T (B s) = ((0 : ℂ) : Y) from hz).trans tx.symm)), rfl⟩
  rw [bij.ncard_eq, ← cycle_normal_form dT inf ram back]
  refine ⟨t, automorphism_rational dt, fun z => ?_⟩
  simp [T]

theorem TwoCycle.rigidity (portrait : TwoCycle F p x y) {R T : Y → Y}
    (hr : Realizes F R) (ht : Realizes F T) : MobiusConjugate R T :=
  (portrait.normal_form hr).trans (portrait.normal_form ht).symm

end Thurston
