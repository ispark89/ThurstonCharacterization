/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import TeichmullerSpace.JordanRegular
public import TeichmullerSpace.JordanProper
public import TeichmullerSpace.JordanLog
public import TeichmullerSpace.JordanMove
public import TeichmullerSpace.Components
public import TeichmullerSpace.Automorphism

@[expose] public section
/-! # Separation by an embedded circle and small postcritical sets

We prove that the complement is not connected. No assertion that the two
sides are disks is required. The curve can be an arbitrary topological
embedding without any local differentiability or polygonal approximation.
-/
open Surface Set Topology
open scoped OnePoint
namespace Thurston

namespace Jordan
/-- The separation part of the Jordan curve theorem in the complex plane. -/
theorem plane {C : Set ℂ} (a : C ≃ₜ Circle) : ¬ IsPreconnected Cᶜ := by
  intro h
  have hc : IsCompact C := isCompact_iff_compactSpace.mpr a.symm.compactSpace
  obtain ⟨f, cf, fin, approx⟩ := finite_zeros_approx hc (fun x => (a x : ℂ))
    (continuous_subtypeVal.comp a.continuous) (fun x => Circle.norm_coe _)
  have dis : Disjoint (f ⁻¹' {0}) C := by
    apply Set.disjoint_left.mpr
    intro x hx cx
    have e := approx ⟨x, cx⟩
    change ‖f x - _‖ < 1 at e
    rw [show f x = 0 from hx, zero_sub, norm_neg, Circle.norm_coe] at e
    exact lt_irrefl _ e
  obtain ⟨r, bound⟩ := hc.isBounded.exists_norm_le
  obtain ⟨e, fix, outside⟩ := move_out (r := max 0 r) hc h fin dis
  have near (x : C) : ‖(f ∘ e.symm) x - (a x : ℂ)‖ < 1 := by
    rw [Function.comp_apply, e.symm_apply_eq.mpr (fix x x.property).symm]
    exact approx x
  obtain ⟨z, hz, zero⟩ := disk_zero a (le_max_left 0 r)
    (fun x hx => (bound x hx).trans (le_max_right _ _)) (cf.comp e.symm.continuous) near
  have out := outside (e.symm z) zero
  rw [e.apply_symm_apply] at out
  exact out.not_ge hz

/-- Pass to a finite chart centered away from the given circle.
Removing its pole preserves connectedness of an open connected set. -/
theorem sphere {S : Type} [TopologicalSpace S] (e : S ≃ₜ OnePoint ℂ)
    {C : Set S} (a : C ≃ₜ Circle) : ¬ IsPreconnected Cᶜ := by
  intro h
  obtain ⟨p, hp⟩ := exists_outside e a
  obtain ⟨t, _, tp⟩ := Sphere.send_to_infty (e p)
  let k := e.trans t
  let A := k '' C
  let B : Set ℂ := OnePoint.some ⁻¹' A
  have kp : k p = ∞ := tp
  have hs : A ⊆ range (OnePoint.some : ℂ → OnePoint ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    exact OnePoint.ne_infty_iff_exists.mp (fun he => hp (k.injective (he.trans kp.symm) ▸ hx))
  have eq : OnePoint.some '' B = A := image_preimage_eq_of_subset hs
  let ab : B ≃ₜ A := (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage B).trans
    (Homeomorph.setCongr eq)
  let ac : B ≃ₜ Circle := (ab.trans (k.image C).symm).trans a
  have cA : IsCompact A := (isCompact_iff_compactSpace.mpr a.symm.compactSpace).image k.continuous
  have hA : IsPreconnected Aᶜ := by
    rw [show A = _ from rfl, ← k.image_compl]
    exact h.image k k.continuous.continuousOn
  exact plane ac (delete_infty cA.isClosed.isOpen_compl hA)

end Jordan

variable {S : Type} [TopologicalSpace S]

/-- Every topological circle separates the reference sphere. -/
theorem separation_of_sphere (e : S ≃ₜ OnePoint ℂ) (P : Set S) : CircleSeparation P := by
  rintro C ⟨a⟩ _
  by_contra! h
  apply Jordan.sphere e a
  obtain ⟨x, hx⟩ := Jordan.exists_outside e a
  have eq := Set.Subset.antisymm (show Cᶜ ⊆ connectedComponentIn Cᶜ x from
    fun y hy => h x hx y hy) (connectedComponentIn_subset _ _)
  rw [eq]
  exact isPreconnected_connectedComponentIn

/-- Each essential sphere curve bounds at least two marked points on
each of two different sides. -/
theorem EssentialCurve.four_le {P C : Set S} (h : EssentialCurve P C)
    (e : S ≃ₜ OnePoint ℂ) (fin : P.Finite) : 4 ≤ P.ncard :=
  h.four_le_of_separation fin (separation_of_sphere e P)

theorem ThurstonMap.noObstruction_of_three [ChartedSpace Plane S] (F : ThurstonMap S)
    (hc : F.P.ncard ≤ 3) : ¬ HasObstruction F :=
  F.noObstruction_of_atMostThree hc (separation_of_sphere F.sphere.some F.P)

end Thurston
