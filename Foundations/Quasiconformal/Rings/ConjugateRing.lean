/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Rings.RingPatch
public import Mathlib.Analysis.Calculus.FDeriv.Star

@[expose] public section
open Surface Surface.FiniteType
/-! # Invariance of ring bounds under conformal and reflected coordinates -/
open Set
noncomputable section
namespace Quasiconformal.Rings

/-- Reflecting both the parameter strip and its image preserves the
holomorphic cylinder and the real translation period. -/
theorem reflected_cylinder (A : Cylinder (∅ : Set ℂ)) :
    ∃ B : Cylinder (∅ : Set ℂ), B.region = star '' A.region ∧ B.modulus = A.modulus := by
  have op : IsOpen (strip A.h) := isOpen_lt Complex.continuous_im.abs continuous_const
  have refl : MapsTo star (strip A.h) (strip A.h) := by
    intro z hz
    simpa only [strip, mem_ofPred_eq, Complex.star_def, Complex.conj_im, abs_neg] using hz
  have hol : DifferentiableOn ℂ (star ∘ A.g ∘ star) (strip A.h) := by
    intro z hz
    have h := (mdifferentiableOn_iff_differentiableOn.mp A.hol).differentiableAt
      (op.mem_nhds (refl hz))
    simpa only [star_star] using h.star_star.differentiableWithinAt (s := strip A.h)
  let B : Cylinder (∅ : Set ℂ) := {
    h := A.h
    c := A.c
    hpos := A.hpos
    cpos := A.cpos
    g := star ∘ A.g ∘ star
    hol := mdifferentiableOn_iff_differentiableOn.mpr hol
    avoids := fun _ _ => notMem_empty _
    embedded := by
      intro z hz w hw
      simp only [Function.comp_apply, star_injective.eq_iff, A.embedded _ (refl hz) _ (refl hw)]
      apply exists_congr
      intro k
      rw [← star_injective.eq_iff (a := z)]
      simp }
  refine ⟨B, ?_, rfl⟩
  change (star ∘ A.g ∘ star) '' strip A.h = star '' (A.g '' strip A.h)
  rw [image_image]
  exact Subset.antisymm (image_subset_iff.mpr fun z hz => ⟨star z, refl hz, rfl⟩)
    (image_subset_iff.mpr fun z hz => ⟨star z, refl hz, by simp⟩)

/-- Reflection of the target preserves the two-sided ring condition. -/
theorem RingOn.conj {D : Set ℂ} {K : ℝ} {f : ℂ → ℂ} (q : RingOn K D f) :
    RingOn K D (fun z => star (f z)) := by
  refine ⟨q.1, fun A inc => ?_⟩
  obtain ⟨B, rb, lo, hi⟩ := q.2 A inc
  obtain ⟨C, rc, mc⟩ := reflected_cylinder B
  exact ⟨C, by rw [rc, rb, image_image], by rw [mc]; exact lo, by rw [mc]; exact hi⟩

/-- An injective holomorphic postcomposition preserves both modulus bounds. -/
theorem RingOn.post {D : Set ℂ} {K : ℝ} {g w : ℂ → ℂ} (q : RingOn K D g)
    (h : DifferentiableOn ℂ w (g '' D)) (inj : InjOn w (g '' D)) :
    RingOn K D (w ∘ g) := by
  refine ⟨q.1, fun A inc => ?_⟩
  obtain ⟨B, rb, lo, hi⟩ := q.2 A inc
  have sub : B.region ⊆ g '' D := rb ▸ image_mono inc
  obtain ⟨C, rc, mc⟩ := patch_cylinder (mdifferentiableOn_iff_differentiableOn.mpr h) inj B sub
  refine ⟨C, ?_, by rw [mc]; exact lo, by rw [mc]; exact hi⟩
  rw [rc, rb, image_image]
  rfl

end Quasiconformal.Rings
end
