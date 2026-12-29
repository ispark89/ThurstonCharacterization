/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Labels
public import Foundations.TeichmullerSpaces.PrescribeMarks
public import Foundations.HyperbolicSurfaces.GeodesicModels

@[expose] public section
open Teichmuller.Extremal
/-! # The thick locus in normalized coordinates

A choice of three ordered labels fixes the Möbius freedom. Every configuration
of the other labels has a representative, and its point in the labelled
quotient is continuous by local inversion of the normalized charts.
-/
open Surface Thurston Thurston.Sphere Set Function Filter Topology
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Labels
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {P : Set S}

section
variable {F : ThurstonMap S} (o : OrderSpec F)

theorem represent {z : LabelSpace F} (inj : Injective z) (nz : ∀ i, z i ≠ 0)
    (no : ∀ i, z i ≠ 1) : ∃ x, Realizes o z x := by
  classical
  let L : Fin 3 ⊕ Index F → F.P := Sum.elim ![o.a,o.b,o.c] o.l
  let A : Fin 3 ⊕ Index F → Y := Sum.elim ![((0:ℂ):Y),((1:ℂ):Y),∞] (fun i => (z i:Y))
  have rest (i) : o.l i ≠ o.a ∧ o.l i ≠ o.b ∧ o.l i ≠ o.c := by
    have h : o.l i ∈ range o.l := mem_range_self _
    rw [o.rest] at h
    simpa using h
  have injL : Injective L := by
    rintro (i|i) (j|j) h
    · fin_cases i <;> fin_cases j <;> first | rfl | exact (o.ab h).elim | exact (o.ab.symm h).elim | exact (o.ac h).elim | exact (o.ac.symm h).elim | exact (o.bc h).elim | exact (o.bc.symm h).elim
    · exfalso
      have r := rest j
      fin_cases i <;> simp [L] at h <;> grind
    · exfalso
      have r := rest i
      fin_cases j <;> simp [L] at h <;> grind
    · exact congrArg Sum.inr (o.l.injective h)
  have onto : Surjective L := by
    intro i
    by_cases h : i ∈ ({o.a,o.b,o.c} : Set F.P)
    · simp only [mem_insert_iff,mem_singleton_iff] at h
      rcases h with rfl|rfl|rfl
      · exact ⟨.inl 0,rfl⟩
      · exact ⟨.inl 1,rfl⟩
      · exact ⟨.inl 2,rfl⟩
    obtain ⟨j,rfl⟩ := (show i ∈ range o.l by rw [o.rest]; exact h)
    exact ⟨.inr j,rfl⟩
  have injA : Injective A := by
    rintro (i|i) (j|j) h
    · fin_cases i <;> fin_cases j <;> simp [A] at h ⊢
    · fin_cases i <;> simp [A,Ne.symm (nz j),Ne.symm (no j)] at h
    · fin_cases j <;> simp [A,nz i,no i] at h
    · exact congrArg Sum.inr (inj (OnePoint.coe_injective h))
  let l := Equiv.ofBijective L ⟨injL,onto⟩
  obtain ⟨m,hm,p⟩ := marked_positions F.sphere F.pcf (A ∘ l.symm) (injA.comp l.symm.injective)
  have val (i) : m (l i) = A i := (p _).trans (congrArg A (l.symm_apply_apply i))
  exact ⟨_,m,hm,rfl,val (.inl 0),val (.inl 1),val (.inl 2),fun i => val (.inr i)⟩

attribute [local instance] metric charts
local instance topologyMod (F : ThurstonMap S) : TopologicalSpace (Moduli F) := moduliTopology F

theorem image_compact (K : Set (LabelSpace F)) (c : IsCompact K)
    (ok : ∀ z ∈ K, Injective z ∧ (∀ i, z i ≠ 0) ∧ (∀ i, z i ≠ 1)) :
    IsCompact {y : Moduli F | ∃ z ∈ K, ∃ x, Realizes o z x ∧ proj F x = y} := by
  choose x hx using fun z : K => represent o (ok z z.property).1
    (ok z z.property).2.1 (ok z z.property).2.2
  let f := proj F ∘ x
  have cont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let e := chartAt (LabelSpace F) (x z)
    have src : x z ∈ e.source := mem_chart_source _ _
    have eq : e (x z) = z.val := Realizes.unique (o := o) (z := e (x z))
      (x := x z) (o.repr _ _ src) (hx z) rfl
    have ht : z.val ∈ e.target := eq ▸ e.map_source src
    have p : Continuous (proj F) := continuous_coinduced_rng
    apply (p.continuousAt.comp (e.continuousAt_symm ht |>.comp
      (continuous_subtypeVal.continuousAt (x := z)))).congr
    filter_upwards [continuous_subtypeVal.continuousAt (x := z) (e.open_target.mem_nhds ht)] with w hw
    have u : Realizes o (e (e.symm w.val)) (e.symm w.val) :=
      o.repr (x z) _ (e.map_target hw)
    rw [e.right_inv hw] at u
    exact u.same (hx w)
  have eq : {y : Moduli F | ∃ z ∈ K, ∃ x, Realizes o z x ∧ proj F x = y} = range f := by
    ext y
    constructor
    · rintro ⟨z,hz,t,ht,rfl⟩
      exact ⟨⟨z,hz⟩,(hx _).same ht⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z,z.property,x z,hx z,rfl⟩
  rw [eq]
  let := isCompact_iff_compactSpace.mp c
  exact isCompact_range cont
end

end Surface.Labels
end
