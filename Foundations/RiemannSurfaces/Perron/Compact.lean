/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Parabolic
public import Foundations.SurfaceTopology.Epstein.EpsteinClosed
public import Foundations.RiemannSurfaces.Cylinders.RegularLocus
public import Mathlib.Geometry.Manifold.Complex
public import TeichmullerSpace.Sphere
public import Mathlib.Analysis.Complex.LocallyUniformLimit
@[expose] public section

open Topology TopologicalSpace Filter Set Metric Complex InnerProductSpace
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron
open scoped OnePoint Thurston.Sphere
open Thurston

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]

omit [T2Space X] in
lemma scalar_mdiff {F : X → ℂ} {x : X}
    (d : DifferentiableAt ℂ (F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x := by
  let j := chartAt ℂ x
  have u : x ∈ j.source := mem_chart_source _ _
  refine (inCharts (f := F) u (mem_chart_source ℂ (F x))).mpr ⟨?_,d⟩
  apply (d.continuousAt.comp (j.continuousAt u)).congr
  filter_upwards [j.open_source.mem_nhds u] with w hw using congrArg F (j.left_inv hw)

def puncture (p : X) : Opens X := ⟨{p}ᶜ,isOpen_compl_singleton⟩

omit [T2Space X] in
lemma mdiff_restrict_back {U : Opens X} {F : X → ℂ} {h : U → ℂ} (d : Hol h univ)
    (q : ∀ y : U, F y.val = h y) (x : U) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x.val := by
  apply scalar_mdiff
  have a := d (chartAt ℂ x) (chart_mem_atlas _ _) _ (mem_chart_target _ _) (mem_univ _)
  apply (show DifferentiableAt ℂ (h ∘ (chartAt ℂ x).symm)
    (chartAt ℂ x.val x.val) from a.differentiableAt).congr_of_eventuallyEq
  filter_upwards [U.chartAt_subtypeVal_symm_eventuallyEq (H := ℂ) (x := x)] with z hz
  exact (congrArg F hz).trans (q _)

variable [CompactSpace X] [PreconnectedSpace X]

theorem puncture_liouville (p : X) : LiouvilleProperty (puncture p) := by
  intro h d b
  let F (x : X) := if m : x ∈ puncture p then h ⟨x,m⟩ else 0
  have q (y : puncture p) : F y.val = h y := dite_eq_left y.property
  let j := chartAt ℂ p
  have u : p ∈ j.source := mem_chart_source _ _
  let g := F ∘ j.symm
  have dg : DifferentiableOn ℂ g (j.target \ {j p}) := by
    intro w hw
    have m : j.symm w ∈ puncture p := by
      intro e
      exact hw.2 ((j.right_inv hw.1).symm.trans (congrArg j e))
    have a := mdiff_restrict_back d q ⟨_,m⟩
    have v := ((inCharts (f := F) (p := p) (j.map_target hw.1)
      (mem_chart_source ℂ (F (j.symm w)))).mp a).2
    rw [show chartAt ℂ p (j.symm w) = w from j.right_inv hw.1] at v
    exact v.differentiableWithinAt
  have bg : BddAbove (norm ∘ g '' (j.target \ {j p})) := by
    refine ⟨1,?_⟩
    rintro _ ⟨w,_,rfl⟩
    change ‖F (j.symm w)‖ ≤ 1
    unfold F
    split
    · apply b
    simp
  have v := j.open_target.mem_nhds (j.map_source u)
  have de := (Complex.differentiableOn_update_limUnder_of_bddAbove v dg bg).differentiableAt v
  let L := limUnder (𝓝[≠] j p) g
  let G := Function.update F p L
  have eq (x : puncture p) : G x.val = h x :=
    (Function.update_of_ne (show x.val ≠ p from x.property) _ _).trans (q x)
  have reg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := by
    intro x
    by_cases n : x = p
    · subst x
      apply scalar_mdiff
      apply de.congr_of_eventuallyEq
      filter_upwards [v] with w hw
      by_cases t : w = j p
      · subst w
        change G (j.symm (j p)) = Function.update g (j p) L (j p)
        simp [G,j.left_inv u]
      have k : j.symm w ≠ p := fun l => t ((j.right_inv hw).symm.trans (congrArg j l))
      exact (Function.update_of_ne k L F).trans (Function.update_of_ne t L g).symm
    exact mdiff_restrict_back d eq ⟨x,n⟩
  intro x y
  exact (eq x).symm.trans ((reg.apply_eq_of_compactSpace x.val y.val).trans (eq y))

omit [PreconnectedSpace X] in
theorem sphere_of_plane (p : X) (f : puncture p ≃ₜ ℂ) (d : Hol f univ) :
    ∃ H : X ≃ₜ OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H.symm := by
  let g : ℂ → X := Subtype.val ∘ f.symm
  have i : IsEmbedding g := IsEmbedding.subtypeVal.comp f.symm.isEmbedding
  have r : range g = {p}ᶜ := by
    rw [show g = Subtype.val ∘ f.symm from rfl,range_comp,f.symm.surjective.range_eq,
      image_univ,Subtype.range_val]
    rfl
  let H := (OnePoint.equivOfIsEmbeddingOfRangeEq p g i r).symm
  have l (x : puncture p) : H x.val = (f x : OnePoint ℂ) := by
    apply H.symm.injective
    rw [H.symm_apply_apply]
    exact (congrArg Subtype.val (f.symm_apply_apply x)).symm
  have q (x : puncture p) : (Sphere.south ∘ H) x.val = f x := by
    rw [Function.comp_apply,l,Sphere.south_coe]
  have a (x : puncture p) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H x.val := by
    have b := mdiff_restrict_back d q x
    have u := mem_chart_source ℂ x.val
    have v := ((inCharts (f := Sphere.south ∘ H) u
      (mem_chart_source ℂ ((Sphere.south ∘ H) x.val))).mp b).2
    refine (inCharts (f := H) u (mem_chart_source ℂ (H x.val))).mpr
      ⟨H.continuous.continuousAt,?_⟩
    rw [l x,Sphere.chart_coe]
    exact v
  have b : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H := by
    intro x
    by_cases n : x = p
    · subst x
      apply RiemannSurface.Cylinders.removable_at H.continuous.continuousAt
      filter_upwards [self_mem_nhdsWithin] with y hy using a ⟨y,hy⟩
    exact a ⟨x,n⟩
  exact ⟨H,b,mdiff_of_lift (f := id) H.symm mdifferentiable_id b
    (fun w => H.apply_symm_apply w) (fun w => finite_singleton w)⟩

theorem uniformize_sphere [SecondCountableTopology X] (H : X ≃ₜ OnePoint ℂ) :
    ∃ H : X ≃ₜ OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H.symm := by
  let p := H.symm ∞
  let g : ℂ → X := H.symm ∘ OnePoint.some
  have i : IsEmbedding g := H.symm.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  have r : range g = (puncture p : Set X) := by
    rw [show g = H.symm ∘ OnePoint.some from rfl,range_comp,←OnePoint.compl_infty]
    change H.symm '' {(∞ : OnePoint ℂ)}ᶜ = {H.symm ∞}ᶜ
    rw [H.symm.image_compl,image_singleton]
  let h : ℂ ≃ₜ puncture p := i.toHomeomorph.trans (Homeomorph.setCongr r)
  let : SimplyConnectedSpace (puncture p) := h.symm.toHomotopyEquiv.simplyConnectedSpace
  let : NoncompactSpace (puncture p) := h.isClosedEmbedding.noncompactSpace
  obtain ⟨f,d,_,_⟩ := parabolic_uniformization (h 0) (puncture_liouville p)
  exact sphere_of_plane p f d

omit [PreconnectedSpace X] in
theorem compact_uniformization [SimplyConnectedSpace X] [SecondCountableTopology X] :
    ∃ H : X ≃ₜ OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H.symm := by
  let : ChartedSpace Surface.Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.chartedSpace
  let : ChartedSpace Surface.Plane X := ChartedSpace.comp Surface.Plane ℂ X
  obtain ⟨H⟩ := Surface.Epstein.closed_recognition X
  exact uniformize_sphere H
end Uniformization.Perron
