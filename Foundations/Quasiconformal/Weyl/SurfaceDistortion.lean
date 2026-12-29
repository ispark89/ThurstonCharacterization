/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.Beltrami.PlanePatch
public import Foundations.Quasiconformal.Rings.PlaneCylinder
public import Foundations.Quasiconformal.Beltrami.BeltramiPaste
public import Foundations.Quasiconformal.Rings.ConjugateRing

@[expose] public section
open Quasiconformal.Rings
/-! # Uniform annular distortion from local Beltrami comparisons

Disjoint plane models allow the coefficients for a countable family of
cylinders to be realized by a single planar solution. Each comparison
may independently include a reflection, which preserves the modulus.
-/
open Set MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace Surface.Weyl
open FiniteType Beltrami

def reflPlane (b : Bool) : ℂ ≃ₜ ℂ :=
  if b then Complex.conjCLE.toHomeomorph else Homeomorph.refl ℂ

private theorem preconnected_region (B : Cylinder (∅ : Set ℂ)) : IsPreconnected B.region := by
  have cv : Convex ℝ (strip B.h) := by
    rw [show strip B.h = Complex.imLm ⁻¹' Ioo (-(B.h / 2)) (B.h / 2) from
      Set.ext fun z => show |z.im| < B.h / 2 ↔ -(B.h / 2) < z.im ∧ z.im < B.h / 2 from abs_lt]
    exact (convex_Ioo _ _).linear_preimage _
  exact cv.isPreconnected.image B.g B.hol.continuousOn

private theorem reflect_ring {K : ℝ} {g : ℂ → ℂ} (q : RingOn K univ g) (b : Bool) :
    RingOn K univ (reflPlane b ∘ g) := by
  cases b
  · exact q
  · exact q.conj

private theorem pull_inj {X : Type} {p : ℂ → X} {D : Set ℂ} (j : InjOn p D) (g : ℂ ≃ₜ ℂ) :
    InjOn (p ∘ g.symm) (g '' D) :=
  j.comp g.symm.injective.injOn (by
    rintro _ ⟨z,hz,rfl⟩
    rwa [Homeomorph.symm_apply_apply])

/-- If each embedded planar patch admits a common distortion bound on its
coefficient and a conformal comparison after solving, the homeomorphism
satisfies a global two-sided modulus inequality. -/
theorem ring_of_patches {X Z : Type}
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {u : X ≃ₜ Z} {k : ℝ} (lt : k < 1)
    (h : ∀ (D : Set ℂ), IsOpen D → IsPreconnected D → ∀ (p : ℂ → X),
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p D → InjOn p D →
      ∃ (b : Bool) (μ : Surface.Beltrami.Coeff), ‖μ‖ ≤ k ∧
        ∀ ν : Surface.Beltrami.Disk, (∀ᵐ z : ℂ, z ∈ D → ν.val z = μ z) →
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u ∘ p ∘ (planeSolution ν).symm ∘ (reflPlane b).symm)
            (reflPlane b '' (planeSolution ν '' D))) : ∃ K, Surface.FiniteType.RingQC K u := by
  by_contra hn
  have bad (i : ℕ) : ∃ A : Cylinder (∅ : Set X),
      ¬ ∃ B : Cylinder (∅ : Set Z), B.region = u '' A.region ∧
        A.modulus / ((i:ℝ) + 1) ≤ B.modulus ∧ B.modulus ≤ ((i:ℝ) + 1) * A.modulus := by
    by_contra no
    exact hn ⟨(i:ℝ) + 1, by simp, fun A => not_not.mp (fun e => no ⟨A,e⟩)⟩
  choose A fail using bad
  obtain ⟨w,sep⟩ := disjoint_centers
  choose B p op inc m hol inj im using fun i => plane_model (A i) (w i)
  choose b μ bound compare using fun i =>
    h _ (op i) (preconnected_region (B i)) (p i) (hol i) (inj i)
  have dis : Pairwise (fun i j => Disjoint (B i).region (B j).region) :=
    fun i j ne => (sep ne).mono (inc i) (inc j)
  obtain ⟨ν,eq⟩ := paste_disks (fun i => (B i).region) op dis μ lt bound
  obtain ⟨K,q,_,_⟩ := plane_patch ν (D := univ) differentiableOn_id (injOn_id _)
  obtain ⟨i,hi⟩ := exists_nat_gt K
  have le : K ≤ (i:ℝ) + 1 := by linarith
  have pos : 0 ≤ (A i).modulus := (div_pos (A i).hpos (A i).cpos).le
  obtain ⟨C,ec,lo,up⟩ := (reflect_ring q (b i)).2 (B i) (subset_univ _)
  have ce : C.region = reflPlane (b i) '' (planeSolution ν '' (B i).region) := by
    rw [image_image]
    exact ec
  have ji := u.injective.comp_injOn (pull_inj (pull_inj (inj i) (planeSolution ν)) (reflPlane (b i)))
  obtain ⟨E,re,me⟩ := patch_cylinder (compare i ν (eq i)) ji C ce.subset
  apply fail i
  refine ⟨E,?_,?_,?_⟩
  · rw [re,ce,image_image,image_image,← im i,image_image]
    simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
  · rw [me]
    rw [m i] at lo
    exact (div_le_div_of_nonneg_left pos (zero_lt_one.trans_le q.1) le).trans lo
  · rw [me,← m i]
    exact up.trans (mul_le_mul_of_nonneg_right le (div_pos (B i).hpos (B i).cpos).le)

end Surface.Weyl
end
