/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.BandPeriods

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {T : ℝ} {p : X} {D : Set ℂ} {f : ℂ → X}

namespace Band

theorem least_tilt {A : Set ℝ} {c : ℝ} (o : IsOpen A) (cv : Convex ℝ A)
    (nf : NaturalDevelopment q (Complex.im ⁻¹' A) f) (cp : 0 < c)
    (per : ∀ z : ℂ, z.im ∈ A → f (z+c) = f z)
    {u v : ℂ} (hu : u.im ∈ A) (hv : v.im ∈ A) (lt : u.im < v.im) (e : f u = f v) :
    ∃ w : ℂ, w.im ∈ A ∧ u.im < w.im ∧ f u = f w ∧
      ∀ x : ℂ, x.im ∈ A → ∀ y : ℂ, y.im ∈ A → x.im < y.im → f x = f y →
        w.im-u.im ≤ y.im-x.im := by
  have op := o.preimage continuous_im
  have cd : Convex ℝ (im ⁻¹' A) := cv.linear_preimage imLm
  let R := {z : ℂ | z.re ∈ Icc 0 c ∧ z.im ∈ Icc u.im v.im}
  have rc : IsCompact R := by
    let g := fun p : ℝ × ℝ => xy p.1 p.2
    have eq : R = g '' (Icc 0 c ×ˢ Icc u.im v.im) := by
      apply subset_antisymm
      · intro z hz; exact ⟨(z.re,z.im),hz,re_add_im _⟩
      rintro _ ⟨⟨x,y⟩,h,rfl⟩
      change x ∈ Icc 0 c ∧ y ∈ Icc u.im v.im at h
      simpa [R,g,xy] using h
    rw [eq]
    exact (isCompact_Icc.prod isCompact_Icc).image (by unfold g xy; fun_prop)
  have sub : R ⊆ im ⁻¹' A := fun z hz => cv.ordConnected.out hu hv hz.2
  let W := (R ∩ f ⁻¹' {f u}) ∩ {z : ℂ | u.im < z.im}
  have fin : W.Finite := (finite_fibre op nf (f u) rc sub).subset inter_subset_left
  have red (z : ℂ) (hz : z.im ∈ Ioc u.im v.im) (h : f z = f u) :
      ∃ w ∈ W, w.im = z.im := by
    obtain ⟨k,hk⟩ := reduce z.re cp
    have a : z.im ∈ A := cv.ordConnected.out hu hv (Ioc_subset_Icc_self hz)
    have eq : (z-(k:ℂ)*c).im = z.im := by simp
    refine ⟨z-(k:ℂ)*c,⟨⟨⟨?_,by rw [eq]; exact Ioc_subset_Icc_self hz⟩,?_⟩,?_⟩,eq⟩
    · simpa using Ico_subset_Icc_self hk
    · exact mem_singleton_iff.mpr ((real_shift per z a k).trans h)
    · change u.im < (z-(k:ℂ)*c).im; rw [eq]; exact hz.1
  obtain ⟨r,hr,_⟩ := red v ⟨lt,le_rfl⟩ e.symm
  obtain ⟨w,hw,low⟩ := Set.exists_min_image W im fin ⟨r,hr⟩
  refine ⟨w,sub hw.1.1,hw.2,(mem_singleton_iff.mp hw.1.2).symm,?_⟩
  intro x hx y hy l h
  by_contra! bad
  have hmem : (u+(y-x)).im ∈ Ioc u.im v.im := by
    have le : w.im ≤ v.im := hw.1.1.2.2
    rw [add_im,sub_im]
    constructor <;> linarith
  have hit := shift op cd nf (u := x) (v := y) hx hy h (z := u) hu
    (show (u+(y-x)).im ∈ A from cv.ordConnected.out hu hv (Ioc_subset_Icc_self hmem))
  obtain ⟨t,ht,eq⟩ := red _ hmem hit
  rw [add_im,sub_im] at eq
  linarith [low t ht]
end Band
end Teichmuller.Hubbard
