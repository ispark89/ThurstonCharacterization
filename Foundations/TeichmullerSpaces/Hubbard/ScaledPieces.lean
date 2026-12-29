/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.UnscaledPieces

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat Teichmuller.Extremal
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {t : ℝ} {D : Set ℂ} {f : ℂ → X}
private def scaleForm (q : QuadraticDifferential P) (t : ℝ) : QuadraticDifferential P where
  coeff e z := (t : ℂ) ^ 2 * q.coeff e z
  zero_off e z h := by rw [q.zero_off e z h, mul_zero]
  analytic e z hz hp := analyticAt_const.mul (q.analytic e z hz hp)
  overlap e f x he hf hx := by rw [q.overlap e f x he hf hx, mul_assoc]
  simple e a ha hp := by
    obtain ⟨u,hu,h⟩ := q.simple e a ha hp
    refine ⟨fun z => (t : ℂ) ^ 2 * u z,analyticAt_const.mul hu,?_⟩
    filter_upwards [h] with z hz
    rw [mul_left_comm,hz]
  integrable e := by
    simp only [norm_mul]
    exact (q.integrable e).const_mul _

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
private theorem scale_area (a : 0 < q.area univ) (tp : 0 < t) :
    (scaleForm q t).area univ = t^2 * q.area univ := by
  let r := OrderIso.mulLeft₀ (t^2) (sq_pos_of_pos tp)
  have e (S : Set ℝ) (h : 0 < sSup S) : t^2 * sSup S = sSup (r '' S) := by
    have ne : S.Nonempty := by
      by_contra bad; rw [Set.not_nonempty_iff_eq_empty.mp bad,Real.sSup_empty] at h
      exact lt_irrefl _ h
    have b : BddAbove S := by
      by_contra bad; rw [csSup_of_not_bddAbove bad,Real.sSup_empty] at h
      exact lt_irrefl _ h
    exact r.map_csSup' ne b
  unfold QuadraticDifferential.area at *
  rw [e _ a]
  congr 1
  apply subset_antisymm
  · rintro _ ⟨n,E,s,m,d,rfl⟩
    refine ⟨_,⟨n,E,s,m,d,rfl⟩,?_⟩
    simp only [scaleForm,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos tp,
      integral_const_mul,← Finset.mul_sum]
    rfl
  rintro _ ⟨_,⟨n,E,s,m,d,rfl⟩,rfl⟩
  refine ⟨n,E,s,m,d,?_⟩
  simp only [scaleForm,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos tp,
    integral_const_mul,← Finset.mul_sum]
  rfl

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
private theorem dilate_nat (n : NaturalDevelopment (scaleForm q t) D f) :
    NaturalDevelopment q ((fun z : ℂ => z * t) ⁻¹' D) (f ∘ fun z => z * t) := by
  let d (z : ℂ) := z * (t:ℂ)
  have hd : Differentiable ℂ d := by unfold d; fun_prop
  refine ⟨n.hol.comp hd.mdifferentiable.mdifferentiableOn (fun _ h => h),
    fun _ h => n.avoids _ h,?_⟩
  intro z hz e he
  have a := n.unit (d z) hz e he
  have b : deriv (e.val ∘ f) (d z) ≠ 0 := by intro eq; simp [eq] at a
  have dd : HasDerivAt d (t:ℂ) z := by simpa using (hasDerivAt_id' z).mul_const (t:ℂ)
  change q.coeff e (e.val (f (d z))) * deriv ((e.val ∘ f) ∘ d) z ^ 2 = 1
  rw [deriv_comp z (differentiableAt_of_deriv_ne_zero b) (hd z),dd.deriv,mul_pow]
  change (t:ℂ)^2 * q.coeff e (e.val (f (d z))) * deriv (e.val ∘ f) (d z) ^ 2 = 1 at a
  linear_combination a

omit [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
private theorem dilate_image {E : Set ℂ} (tp : 0 < t)
    (mem : ∀ z : ℂ, z * t ∈ D ↔ z ∈ E) :
    f '' D = (f ∘ fun z : ℂ => z * t) '' E := by
  have ne : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr tp.ne'
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    have dz : z/t * (t:ℂ) = z := div_mul_cancel₀ _ ne
    exact ⟨z/t,(mem _).mp (by rw [dz]; exact hz),congrArg f dz⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,(mem _).mpr hz,rfl⟩

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
private theorem dilate_cylinder (tp : 0 < t) {U : Set X} (h : CylinderImage (scaleForm q t) U) :
    CylinderImage q U := by
  obtain ⟨B,nf,rfl⟩ := h
  let d (z : ℂ) := z * (t : ℂ)
  have ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tp.ne'
  have mem (z : ℂ) : d z ∈ strip B.h ↔ z ∈ strip (B.h/t) := by
    simp only [d, strip, mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, abs_mul, abs_of_pos tp]
    rw [← lt_div_iff₀ tp, div_right_comm]
  have emb (z : ℂ) (hz : z ∈ strip (B.h/t)) (v : ℂ) (hv : v ∈ strip (B.h/t)) :
      B.g (d z) = B.g (d v) ↔ ∃ k : ℤ, z = v + (k : ℂ) * ((B.c/t : ℝ) : ℂ) := by
    rw [B.embedded _ ((mem _).mpr hz) _ ((mem _).mpr hv)]
    refine exists_congr fun k => ?_
    dsimp only [d]
    rw [Complex.ofReal_div, ← mul_div_assoc, ← mul_left_inj' (a := z) ne, add_mul, div_mul_cancel₀ _ ne]
  have nd : NaturalDevelopment q (strip (B.h/t)) (B.g ∘ d) :=
    (dilate_nat nf).mono (fun z hz => (mem z).mpr hz)
  exact ⟨⟨B.h/t,B.c/t,div_pos B.hpos tp,div_pos B.cpos tp,B.g ∘ d,nd.hol,nd.avoids,emb⟩,
    nd,dilate_image tp mem⟩

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
private theorem dilate_rectangle (tp : 0 < t) {L : ℝ} {U : Set X}
    (h : LongImage (scaleForm q t) (L*t) U) : LongImage q L U := by
  obtain ⟨b,H,f,lb,hp,nf,j,rfl⟩ := h
  have mem (z : ℂ) : z * t ∈ flowBox b H ↔ z ∈ flowBox (b/t) (H/t) := by
    simp only [flowBox,mem_ofPred_eq,mem_Ioo,mul_re,mul_im,ofReal_re,ofReal_im,mul_zero,
      sub_zero,zero_add,lt_div_iff₀ tp,mul_pos_iff_of_pos_right tp]
  have ne : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr tp.ne'
  refine ⟨b/t,H/t,f ∘ fun z : ℂ => z*t,(lt_div_iff₀ tp).mpr lb,div_pos hp tp,
    (dilate_nat nf).mono (fun z hz => (mem z).mpr hz),?_,dilate_image tp mem⟩
  exact fun z hz w hw e => mul_right_cancel₀ ne (j ((mem z).mpr hz) ((mem w).mpr hw) e)

/-- Hubbard I, Proposition 5.3.4 on a compact connected surface for any nonzero
differential. Rescale the length threshold along with the natural coordinates. -/
theorem proposition_5_3_4_nonzero [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]
    (nz : ∃ x, x ∉ q.zeroLocus) {L : ℝ} (lp : 0 < L) :
    ∃ G : Set (Set X), G.Finite ∧ G.PairwiseDisjoint id ∧ closure (⋃ U ∈ G, U) = univ ∧
      ∀ U ∈ G, IsOpen U ∧ (CylinderImage q U ∨ LongImage q L U) := by
  have a := area_positive nz
  let t := Real.sqrt (q.area univ)⁻¹
  have tp : 0 < t := Real.sqrt_pos.mpr (inv_pos.mpr a)
  have one : (scaleForm q t).area univ = 1 := by
    rw [scale_area a tp,show t^2 = (q.area univ)⁻¹ from Real.sq_sqrt (inv_nonneg.mpr a.le),
      inv_mul_cancel₀ a.ne']
  obtain ⟨G,fin,dis,cov,data⟩ := proposition_5_3_4_unit one (mul_pos lp tp)
  refine ⟨G,fin,dis,cov,?_⟩
  intro U hu
  exact ⟨(data U hu).1,(data U hu).2.imp (dilate_cylinder tp) (dilate_rectangle tp)⟩
end Teichmuller.Hubbard
