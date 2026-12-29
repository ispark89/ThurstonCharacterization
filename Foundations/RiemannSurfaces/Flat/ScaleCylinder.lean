/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FlatPresentation

@[expose] public section
open Surface Surface.FiniteType
/-! # Changing the transverse weight of a horizontal cylinder

For t > 0 replace g(z) by g(tz), and q by q/t². This preserves the
region and the core and divides both flat dimensions by t. -/
open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}
  {q : QuadraticDifferential P} {B : Cylinder P} {t : ℝ}

private def reweight (q : QuadraticDifferential P) (t : ℝ) : QuadraticDifferential P where
  coeff e z := ((t : ℂ) ^ 2)⁻¹ * q.coeff e z
  zero_off e z h := by rw [q.zero_off e z h, mul_zero]
  analytic e z hz hp := analyticAt_const.mul (q.analytic e z hz hp)
  overlap e f x he hf hx := by rw [q.overlap e f x he hf hx, mul_assoc]
  simple e a ha hp := by
    obtain ⟨u,hu,h⟩ := q.simple e a ha hp
    refine ⟨fun z => ((t : ℂ) ^ 2)⁻¹ * u z,analyticAt_const.mul hu,?_⟩
    filter_upwards [h] with z hz
    rw [mul_left_comm,hz]
  integrable e := by
    simp only [norm_mul]
    exact (q.integrable e).const_mul _

private theorem reparam (h : q.horizontal B) (ht : 0 < t) :
    ∃ C : Cylinder P, (reweight q t).horizontal C ∧ C.region = B.region ∧
      C.core = B.core ∧ C.h = B.h / t := by
  let d (z : ℂ) := z * (t : ℂ)
  have ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have mem (z : ℂ) : d z ∈ strip B.h ↔ z ∈ strip (B.h/t) := by
    simp only [d, strip, mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, abs_mul, abs_of_pos ht]
    rw [← lt_div_iff₀ ht, div_right_comm]
  have emb (z : ℂ) (hz : z ∈ strip (B.h/t)) (v : ℂ) (hv : v ∈ strip (B.h/t)) :
      B.g (d z) = B.g (d v) ↔ ∃ k : ℤ, z = v + (k : ℂ) * ((B.c/t : ℝ) : ℂ) := by
    rw [B.embedded _ ((mem _).mpr hz) _ ((mem _).mpr hv)]
    refine exists_congr fun k => ?_
    dsimp only [d]
    rw [Complex.ofReal_div, ← mul_div_assoc, ← mul_left_inj' (a := z) ne, add_mul, div_mul_cancel₀ _ ne]
  have hd : Differentiable ℂ d := by unfold d; fun_prop
  let C : Cylinder P :=
    ⟨B.h/t, B.c/t, div_pos B.hpos ht, div_pos B.cpos ht, B.g ∘ d,
     B.hol.comp hd.mdifferentiable.mdifferentiableOn (fun z hz => (mem _).mpr hz),
     fun z hz => B.avoids _ ((mem _).mpr hz), emb⟩
  refine ⟨C,?_,?_,?_,rfl⟩
  · intro z hz e he
    have a := h (d z) ((mem _).mpr hz) e he
    have b : deriv (e.val ∘ B.g) (d z) ≠ 0 := by
      intro eq
      simp [eq] at a
    have dd : HasDerivAt d (t : ℂ) z := by
      simpa using (hasDerivAt_id' z).mul_const (t : ℂ)
    change ((t : ℂ)^2)⁻¹ * q.coeff e (e.val (B.g (d z))) *
      deriv ((e.val ∘ B.g) ∘ d) z ^ 2 = 1
    rw [deriv_comp z (differentiableAt_of_deriv_ne_zero b) (hd z),dd.deriv,mul_pow]
    rw [mul_assoc,← mul_assoc (q.coeff _ _),a,one_mul,inv_mul_cancel₀ (pow_ne_zero _ ne)]
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨d z,(mem z).mpr hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      have dz : d (z/t) = z := div_mul_cancel₀ _ ne
      exact ⟨z/t,(mem _).mp (dz.symm ▸ hz),congrArg B.g dz⟩
  · ext x
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x*t,by simp [C,d]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x/t,by simp [C,d,div_mul_cancel₀ _ ne]⟩

private theorem reweight_cancel (q : QuadraticDifferential P) (ht : 0 < t) :
    reweight (reweight q t) t⁻¹ = q := by
  have ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have eq : (reweight (reweight q t) t⁻¹).coeff = q.coeff := by
    funext e z
    simp only [reweight,Complex.ofReal_inv,inv_pow,inv_inv]
    rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ne),one_mul]
  suffices inj : Function.Injective (@QuadraticDifferential.coeff X _ _ P) from inj eq
  rintro ⟨a,_⟩ ⟨b,_⟩ (ab : a = b)
  subst b
  rfl

/-- Arbitrary positive height in the same core class. Inclusion maximality
survives because any larger horizontal cylinder could be scaled back. -/
theorem rescale_filling (h : (Presentation.charts X).Maximal q B)
    (full : (Presentation.charts X).Almost (fun x => x ∈ B.region))
    {w : ℝ} (hw : 0 < w) :
    ∃ (q' : QuadraticDifferential P) (B' : Cylinder P),
      (Presentation.charts X).Maximal q' B' ∧
      (Presentation.charts X).Almost (fun x => x ∈ B'.region) ∧
      B'.core = B.core ∧ B'.h = w := by
  have ht := div_pos B.hpos hw
  obtain ⟨C,hc,r,c,a⟩ := reparam (q := q) h.1 ht
  refine ⟨_,C,⟨hc,?_⟩,by rwa [r],c,a.trans (div_div_cancel₀ B.hpos.ne')⟩
  intro D hd inc
  obtain ⟨E,he,s,-,-⟩ := reparam (q := reweight q (B.h/w)) hd (inv_pos.mpr ht)
  rw [reweight_cancel q ht] at he
  rw [r,← s] at inc ⊢
  exact h.2 E he inc

end RiemannSurface.Flat
end
