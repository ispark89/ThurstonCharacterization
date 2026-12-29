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

variable {A : Set ℝ}

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace X] [ChartedSpace ℂ X] in
theorem iterate (cv : Convex ℝ A) {b : ℂ} (bp : 0 < b.im)
    (per : ∀ z : ℂ, z.im ∈ A → (z+b).im ∈ A → f (z+b) = f z)
    (z : ℂ) (hz : z.im ∈ A) (k : ℤ) (m : (z-(k:ℂ)*b).im ∈ A) :
    f (z-(k:ℂ)*b) = f z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have ip : 0 ≤ (i:ℝ)*b.im := by positivity
    have mi : (z-((i:ℤ):ℂ)*b).im ∈ A := by
      apply cv.ordConnected.out m hz
      simp [mem_Icc]
      constructor <;> linarith
    rw [← ih mi]
    have eq : z-((↑i+1:ℤ):ℂ)*b + b = z-((i:ℤ):ℂ)*b := by push_cast; ring
    exact (per _ m (by rw [eq]; exact mi)).symm.trans (congrArg f eq)
  | pred i ih =>
    have ip : 0 ≤ (i:ℝ)*b.im := by positivity
    have mi : (z-((-↑i:ℤ):ℂ)*b).im ∈ A := by
      apply cv.ordConnected.out hz m
      simp [mem_Icc]
      constructor <;> linarith
    rw [← ih mi]
    have eq : z-((-↑i:ℤ):ℂ)*b + b = z-((-↑i-1:ℤ):ℂ)*b := by push_cast; ring
    exact (congrArg f eq.symm).trans (per _ mi (by rw [eq]; exact m))

theorem dense_cell (o : IsOpen A) (cv : Convex ℝ A)
    (nf : NaturalDevelopment q (im ⁻¹' A) f) {u v : ℂ} (hu : u.im ∈ A) (hv : v.im ∈ A)
    (lt : u.im < v.im) (e : f u = f v) :
    f '' (im ⁻¹' A) ⊆ closure (f '' (im ⁻¹' Ioo u.im v.im)) := by
  have cl : closure (im ⁻¹' Ioo u.im v.im) = im ⁻¹' Icc u.im v.im := by
    rw [← isOpenMap_im.preimage_closure_eq_closure_preimage continuous_im,closure_Ioo lt.ne]
  have sub : closure (im ⁻¹' Ioo u.im v.im) ⊆ im ⁻¹' A := by
    rw [cl]; exact preimage_mono (cv.ordConnected.out hu hv)
  refine Subset.trans ?_ (nf.hol.continuousOn.mono sub).image_closure
  rw [cl]
  rintro _ ⟨z,hz,rfl⟩
  have bp : 0 < (v-u).im := by simpa using lt
  obtain ⟨k,hk⟩ := reduce (z.im-u.im) bp
  have m : (z-(k:ℂ)*(v-u)).im ∈ Icc u.im v.im := by
    simp only [sub_im,mul_im,intCast_im,intCast_re,zero_mul,add_zero]
    simp only [sub_im,mem_Ico] at hk
    constructor <;> linarith [hk.1,hk.2]
  refine ⟨_,m,iterate cv bp ?_ z hz k (cv.ordConnected.out hu hv m)⟩
  exact fun w x y => shift (o.preimage continuous_im) (cv.linear_preimage imLm) nf
    (u := u) (v := v) hu hv e x y
end Band
end Teichmuller.Hubbard
