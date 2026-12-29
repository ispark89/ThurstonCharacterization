/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.QuadraticDifferentials.FlatPresentation
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Surface Surface.FiniteType
/-! # The length-area estimate on a cylinder

The supporting line to the square function at c / b gives both
Cauchy–Schwarz and rigidity of the speed on almost every horizontal
slice in the equality case. -/
open MeasureTheory Set Complex Filter
noncomputable section
namespace RiemannSurface.Flat

private theorem line_estimate {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (f : ℝ → ℝ) (meas : Measurable f) (pos : ∀ x, 0 ≤ f x)
    (int : IntegrableOn (fun x => (f x)^2) (Ioo 0 b))
    (lo : IntegrableOn f (Ioo 0 b) → c ≤ ∫ x in Ioo 0 b, f x) :
    c^2/b ≤ (∫ x in Ioo 0 b, (f x)^2) ∧
    ((∫ x in Ioo 0 b, (f x)^2) = c^2/b → (∫ x in Ioo 0 b, f x) = c ∧
      (∀ᵐ x : ℝ ∂volume.restrict (Ioo 0 b), f x = c/b)) := by
  have fn : IntegrableOn f (Ioo 0 b) := by
    apply (int.add (integrable_const (1 : ℝ))).mono' meas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (pos x)]
    change f x ≤ (f x)^2 + 1
    nlinarith [sq_nonneg (f x - 1)]
  let r := c/b
  have rp : 0 < r := div_pos hc hb
  have reg : IntegrableOn (fun _ => r^2) (Ioo 0 b) := integrable_const _
  have est : (∫ x in Ioo 0 b, 2*r * f x) ≤ ∫ x in Ioo 0 b, (f x)^2 + r^2 := by
    apply integral_mono (fn.const_mul _) (int.add reg)
    exact fun x => show 2*r * f x ≤ (f x)^2 + r^2 by nlinarith [sq_nonneg (f x-r)]
  rw [integral_const_mul,integral_add int reg,setIntegral_const,Real.volume_real_Ioo,
    sub_zero,max_eq_left hb.le,smul_eq_mul] at est
  have iden : b * r^2 = c^2/b := by unfold r; field_simp
  have iden' : 2*r*c = 2*(c^2/b) := by unfold r; ring
  rw [iden] at est
  have ll := lo fn
  constructor
  · linarith [mul_le_mul_of_nonneg_left ll (show 0 ≤ 2*r by positivity)]
  · intro e
    have len : (∫ x in Ioo 0 b, f x) = c := by
      apply le_antisymm _ ll
      apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
      linarith
    refine ⟨len,?_⟩
    have sqform : (fun x => (f x - r)^2) = (fun x => (f x)^2 + r^2 - 2*r * f x) := by
      funext x
      ring
    have sqint : IntegrableOn (fun x => (f x - r)^2) (Ioo 0 b) := by
      rw [sqform]
      exact (int.add reg).sub (fn.const_mul _)
    have sumint : IntegrableOn (fun x => (f x)^2 + r^2) (Ioo 0 b) := int.add reg
    have vanish : (∫ x in Ioo 0 b, (f x - r)^2) = 0 := by
      rw [sqform, integral_sub sumint (fn.const_mul (2*r)), integral_const_mul,
        integral_add int reg, setIntegral_const, Real.volume_real_Ioo, sub_zero,
        max_eq_left hb.le, smul_eq_mul, iden, len, iden', e]
      ring
    have eq := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => sq_nonneg (f x - r)) sqint).mp vanish
    filter_upwards [eq] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {P : Set X}

/-- A lower bound for horizontal lengths gives the cylinder area inequality.
Equality forces almost every horizontal leaf to realize that lower bound
at constant speed almost everywhere. -/
theorem flat_integral (B : Cylinder P) {c : ℝ} (hc : 0 < c)
    (ρ : ℂ → ℝ) (meas : Measurable ρ) (pos : ∀ z, 0 ≤ ρ z)
    (int : IntegrableOn (fun z => (ρ z)^2) (flatRect B))
    (lo : ∀ y : ℝ, |y| < B.h / 2 →
      IntegrableOn (fun x : ℝ => ρ (x + y*I)) (Ioo 0 B.c) →
      c ≤ ∫ x in Ioo (0:ℝ) B.c, ρ (x + y*I)) :
    B.modulus * c^2 ≤ (∫ z in flatRect B, (ρ z)^2) ∧
    ((∫ z in flatRect B, (ρ z)^2) = B.modulus * c^2 →
      ∀ᵐ y : ℝ, |y| < B.h/2 → (∫ x in Ioo (0:ℝ) B.c, ρ (x + y*I)) = c ∧
        (∀ᵐ x : ℝ ∂volume.restrict (Ioo 0 B.c), ρ (x + y*I) = c/B.c)) := by
  let U := Ioo 0 B.c
  let V := Ioo (-(B.h/2)) (B.h/2)
  let F := fun p : ℝ × ℝ => (ρ (p.1 + p.2*I))^2
  have mr : MeasurableSet (flatRect B) :=
    (isOpen_lt continuous_im.abs continuous_const).measurableSet.inter
      (measurableSet_Ioo.preimage continuous_re.measurable)
  have vp := (volume_preserving_equiv_real_prod.symm measurableEquivRealProd).restrict_preimage mr
  have pr : measurableEquivRealProd.symm ⁻¹' flatRect B = U ×ˢ V := by
    ext p
    change (|p.2| < B.h / 2 ∧ p.1 ∈ U) ↔ (p.1 ∈ U ∧ p.2 ∈ V)
    rw [abs_lt,and_comm]
    rfl
  rw [pr] at vp
  change MeasurePreserving _ ((volume.prod volume).restrict (U ×ˢ V)) _ at vp
  rw [← Measure.prod_restrict] at vp
  have eq (p : ℝ × ℝ) : measurableEquivRealProd.symm p = p.1 + p.2*I := by
    apply Complex.ext <;> simp
  have hF : Integrable F ((volume.restrict U).prod (volume.restrict V)) := by
    have h := (vp.integrable_comp_emb measurableEquivRealProd.symm.measurableEmbedding).mpr int
    simp only [Function.comp_def,eq] at h
    exact h
  let E := fun y : ℝ => ∫ x in U, F (x,y)
  have he : (∫ z in flatRect B, (ρ z)^2) = ∫ y in V, E y := by
    rw [← vp.integral_comp' (fun z => (ρ z)^2)]
    simp_rw [eq]
    exact integral_prod_symm F hF
  let a := c^2/B.c
  have ea : B.modulus * c^2 = ∫ _y in V, a := by
    rw [setIntegral_const, Real.volume_real_Ioo, show B.h/2 - -(B.h/2) = B.h by ring,
      max_eq_left B.hpos.le,smul_eq_mul]
    unfold a Cylinder.modulus
    ring
  have hl : ∀ᵐ y ∂volume.restrict V, a ≤ E y ∧
      (E y = a → (∫ x in U, ρ (x + y*I)) = c ∧
        (∀ᵐ x : ℝ ∂volume.restrict U, ρ (x + y*I) = c/B.c)) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet V from measurableSet_Ioo),
      hF.prod_left_ae] with y hy fi
    exact line_estimate B.cpos hc (fun x : ℝ => ρ (x + y*I))
      (meas.comp (by fun_prop : Measurable fun x : ℝ => (x:ℂ) + y*I))
      (fun _ => pos _) fi (lo y (abs_lt.mpr hy))
  have hi : IntegrableOn E V := hF.integral_prod_right
  have ha : IntegrableOn (fun _ => a) V := integrable_const _
  have lb : (fun _ => a) ≤ᵐ[volume.restrict V] E := hl.mono fun _ h => h.1
  rw [he,ea]
  refine ⟨integral_mono_ae ha hi lb,?_⟩
  intro e
  have nz : 0 ≤ᵐ[volume.restrict V] E - (fun _ => a) := lb.mono fun _ l => sub_nonneg.mpr l
  have z := (integral_eq_zero_iff_of_nonneg_ae nz (hi.sub ha)).mp
    (by simp only [Pi.sub_apply]; rw [integral_sub hi ha,e,sub_self])
  have h := (ae_restrict_iff' (show MeasurableSet V from measurableSet_Ioo)).mp
    (show ∀ᵐ y : ℝ ∂volume.restrict V, (∫ x in U, ρ (x + y*I)) = c ∧
        (∀ᵐ x : ℝ ∂volume.restrict U, ρ (x + y*I) = c/B.c) from
      (hl.and z).mono fun _ l => l.1.2 (sub_eq_zero.mp l.2))
  exact h.mono fun _ l hy => l (abs_lt.mp hy)

end RiemannSurface.Flat
end
