/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.FiniteType
public import Foundations.Quasiconformal.Weyl.WeylJacobian
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
open Surface Surface.FiniteType
/-! # Area of a single period of a strip embedding

Translate the pieces of the image into a half-open fundamental rectangle.
Equivariance and injectivity make these pieces disjoint. On the source
we apply change of variables only at points of differentiability. -/
open MeasureTheory Set Complex Filter
open scoped ENNReal
noncomputable section
namespace RiemannSurface.Cylinders

def unitRect (H : ℝ) : Set ℂ := {z | z ∈ strip H ∧ z.re ∈ Ioo 0 1}

variable {H L : ℝ} {f : ℂ → ℂ}

private def cell (L : ℝ) : Set ℂ :=
  measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ Ioo (-(L/2)) (L/2))

private theorem cell_meas (L : ℝ) : MeasurableSet (cell L) :=
  (measurableSet_Ico.prod measurableSet_Ioo).preimage measurableEquivRealProd.measurable

private theorem cell_volume (L : ℝ) : volume (cell L) = ENNReal.ofReal L := by
  rw [cell, volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ioo).nullMeasurableSet]
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo,
    show L/2 - -(L/2) = L by ring, sub_zero, ENNReal.ofReal_one, one_mul]

private theorem translate (step : ∀ z ∈ strip H, f (z + 1) = f z + 1)
    (z : ℂ) (hz : z ∈ strip H) (n : ℤ) : f (z + n) = f z + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,← add_assoc,step _ (by simpa [strip] using hz),ih,add_assoc]
  | pred n ih =>
    rw [Int.cast_sub,Int.cast_one,← add_sub_assoc,← add_sub_assoc]
    have eq := step (z + (↑(-↑n : ℤ) : ℂ) - 1) (by simpa [strip] using hz)
    rw [sub_add_cancel,ih] at eq
    exact eq_sub_of_add_eq eq.symm

private theorem image_area (c : ContinuousOn f (strip H)) (b : BijOn f (strip H) (strip L))
    (step : ∀ z ∈ strip H, f (z + 1) = f z + 1) {D : Set ℂ}
    (md : MeasurableSet D) (sub : D ⊆ unitRect H) : volume (f '' D) ≤ ENNReal.ofReal L := by
  let s := f '' D
  let cut (k : ℤ) := cell L ∩ ((fun z => z + (k:ℂ)) ⁻¹' s)
  let part (k : ℤ) := (fun z => z + ((-k:ℤ):ℂ)) ⁻¹' cut k
  have inc : D ⊆ strip H := fun _ hz => (sub hz).1
  have inside : s ⊆ strip L := (b.mapsTo.mono_left inc).image_subset
  have ms : MeasurableSet s := md.image_of_continuousOn_injOn (c.mono inc) (b.injOn.mono inc)
  have me (k : ℤ) : MeasurableSet (cut k) :=
    (cell_meas L).inter (ms.preimage (measurable_id.add measurable_const))
  have cov : s ⊆ ⋃ k, part k := by
    intro z hz
    let k := ⌊z.re⌋
    have eq : z + ((-k:ℤ):ℂ) + k = z := by simp
    refine mem_iUnion.mpr ⟨k, ?_, show z + ((-k:ℤ):ℂ) + k ∈ s from eq.symm ▸ hz⟩
    change (z + ((-k:ℤ):ℂ)).re ∈ Ico 0 1 ∧
      (z + ((-k:ℤ):ℂ)).im ∈ Ioo (-(L/2)) (L/2)
    simp only [sub_re, sub_im, intCast_im, intCast_re, Int.cast_neg, sub_zero, ← sub_eq_add_neg]
    exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,abs_lt.mp (inside hz)⟩
  have disj : Pairwise (Function.onFun Disjoint cut) := by
    intro k l ne
    apply Set.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨z,hz,ez⟩ : t + k ∈ s := ht.2
    obtain ⟨w,hw,ew⟩ : t + l ∈ s := ht'.2
    have e : z = w + ((k-l:ℤ):ℂ) := by
      apply b.injOn (inc hz) (by simpa [strip] using inc hw)
      rw [translate step w (inc hw),ez,ew,Int.cast_sub]
      ring
    have re : z.re = w.re + ↑(k-l : ℤ) := by rw [e,add_re,intCast_re]
    have zw : z = w := Complex.ext
      ((Int.fract_eq_self.mpr (Ioo_subset_Ico_self (sub hz).2)).symm.trans
        (by rw [re, Int.fract_add_intCast, Int.fract_eq_self.mpr (Ioo_subset_Ico_self (sub hw).2)]))
      (by simp [e])
    subst w
    exact ne (by exact_mod_cast add_left_cancel (ez.symm.trans ew))
  calc
    _ ≤ ∑' k, volume (part k) := (measure_mono cov).trans (measure_iUnion_le _)
    _ ≤ ∑' k, volume (cut k) := tsum_le_tsum fun k =>
      (measure_preimage_add_right volume _ (cut k)).le
    _ = volume (⋃ k, cut k) := (measure_iUnion disj me).symm
    _ ≤ volume (cell L) := measure_mono (iUnion_subset fun _ => inter_subset_left)
    _ = _ := cell_volume L

private theorem determinant (T : ℂ →L[ℝ] ℂ) : T.det = Weyl.jac T := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, Weyl.jac]
  ring

/-- The absolute Jacobian on an open unit rectangle is integrable and
its integral is bounded by the target height. No null-set preservation
is required from the map, since only the regular part is counted. -/
theorem strip_area (_hp : 0 < H) (lp : 0 < L) (c : ContinuousOn f (strip H))
    (b : BijOn f (strip H) (strip L))
    (step : ∀ z ∈ strip H, f (z + 1) = f z + 1)
    (diff : ∀ᵐ z : ℂ, z ∈ strip H → DifferentiableAt ℝ f z) :
    IntegrableOn (fun z => |Weyl.jac (fderiv ℝ f z)|) (unitRect H) ∧
    (∫ z in unitRect H, |Weyl.jac (fderiv ℝ f z)|) ≤ L := by
  let D := unitRect H ∩ {z | DifferentiableAt ℝ f z}
  have op : IsOpen (strip H) := isOpen_lt Complex.continuous_im.abs continuous_const
  have rect : MeasurableSet (unitRect H) :=
    op.measurableSet.inter (measurableSet_Ioo.preimage Complex.continuous_re.measurable)
  have md : MeasurableSet D := rect.inter (measurableSet_of_differentiableAt ℝ f)
  have eq : unitRect H =ᵐ[volume] D := by
    filter_upwards [diff] with z hz
    exact ⟨fun h => ⟨h,hz h.1⟩,fun h => h.1⟩
  have inj : InjOn f D := b.injOn.mono fun _ hz => hz.1.1
  have df : ∀ z ∈ D, HasFDerivWithinAt f (fderiv ℝ f z) D z := fun z hz =>
    (show DifferentiableAt ℝ f z from hz.2).hasFDerivAt.hasFDerivWithinAt
  have bound := image_area c b step md inter_subset_left
  have finite : volume (f '' D) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound
  have int : IntegrableOn (fun _ => (1:ℝ)) (f '' D) := integrableOn_const finite
  have le : (∫ _ in f '' D, (1:ℝ)) ≤ L := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal lp.le bound
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume md df inj] at int
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md df inj] at le
  simp only [smul_eq_mul, mul_one, determinant] at int le
  unfold IntegrableOn
  rw [Measure.restrict_congr_set eq]
  exact ⟨int,le⟩

end RiemannSurface.Cylinders
end
