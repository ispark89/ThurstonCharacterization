/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.SimplyConnected
public import Foundations.RiemannSurfaces.Perron.Models
public import TeichmullerSpace.JordanPuncture
@[expose] public section
open Topology TopologicalSpace Filter Set Metric Complex Surface Surface.Collar
open scoped Manifold ContDiff Classical Thurston.Sphere
noncomputable section
namespace Uniformization.Perron

variable (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]

def PlaneCovered : Prop := ∃ p : ℂ → X, IsCoveringMap p ∧ Function.Surjective p ∧
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p

def SphereCovered : Prop := ∃ p : OnePoint ℂ → X, IsCoveringMap p ∧ Function.Surjective p ∧
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p

variable [T2Space X] [ConnectedSpace X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ) ω X]

theorem cover_alternative : SphereCovered X ∨ PlaneCovered X ∨ Nonempty (Cover X) := by
  obtain ⟨Y,t,s,c,j,b,l,q,cov,sur,d⟩ := analytic_universal (X := X)
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  rcases simply_connected_uniformization y with ⟨f,_,a⟩|⟨f,_,_,a⟩|⟨f,_,_,a⟩
  · exact Or.inl ⟨_,cov.comp_homeomorph f.symm,sur.comp f.symm.surjective,d.comp a⟩
  · exact Or.inr (Or.inl ⟨_,cov.comp_homeomorph f.symm,sur.comp f.symm.surjective,
      d.comp (plane_hol f a)⟩)
  exact Or.inr (Or.inr (disk_cover cov sur d f a))

theorem open_cover_alternative [NoncompactSpace X] : PlaneCovered X ∨ Nonempty (Cover X) := by
  apply (cover_alternative X).resolve_left
  rintro ⟨q,cov,sur,_⟩
  exact noncompact_univ X (by rw [←sur.range_eq]; exact isCompact_range cov.continuous)

variable {X}
omit [SecondCountableTopology X] [IsManifold 𝓘(ℂ) ω X] in
lemma connected_open_part {P : Set X} (fin : P.Finite) : ConnectedSpace ↥Pᶜ := by
  have pc : IsPreconnected (univ \ P) := by
    induction P,fin using Set.Finite.induction_on with
    | empty => simpa using (isPreconnected_univ : IsPreconnected (univ : Set X))
    | @insert x K _ hk ih =>
      rw [show univ \ insert x K = (univ \ K) \ {x} by ext; simp; tauto]
      exact Thurston.Jordan.delete_chart (isOpen_univ.sdiff hk.isClosed) ih
        (chartAt ℂ x) (mem_chart_source _ _)
  rw [compl_eq_univ_sdiff]
  apply isConnected_iff_connectedSpace.mp
  refine ⟨?_,pc⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let e := chartAt ℂ x
  have m : x ∈ e.source := mem_chart_source _ _
  obtain ⟨w,hw,n⟩ := (infinite_of_mem_nhds (e x) (e.open_target.mem_nhds (e.map_source m))).exists_notMem_finite (fin.image e)
  exact ⟨e.symm w,mem_univ _,fun h => n ⟨_,h,e.right_inv hw⟩⟩

omit [SecondCountableTopology X] [IsManifold 𝓘(ℂ) ω X] in
lemma open_part_noncompact {P : Set X} (fin : P.Finite) (ne : P.Nonempty) :
    NoncompactSpace ↥Pᶜ := by
  constructor
  intro h
  have c : IsCompact (Pᶜ : Set X) := isCompact_iff_compactSpace.mpr ⟨h⟩
  have := connected_open_part fin
  have u := (isConnected_iff_connectedSpace.mpr this).nonempty
  have v : IsClopen (Pᶜ : Set X) := ⟨c.isClosed,fin.isClosed.isOpen_compl⟩
  obtain ⟨x,hx⟩ := ne
  exact (show x ∈ Pᶜ by rw [v.eq_univ u]; trivial) hx

end Uniformization.Perron
