/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.Area
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Topology.EMetricSpace.PathLength
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# From long rectangles to the horizontal estimates

Hubbard, vol. 1, §5.3, Lemma 5.3.9. A cylinder is cut along a seam for
integration. In the comparison of paths it is treated as a family of loops.
The two endpoint tracks only enter the estimate for open segments.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Teichmuller.Hubbard

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {h n J : X → ℝ} {ε δ K L : ℝ}

/-- Area coordinates on a rectangle or a cylinder cut once across its width.
Only the open Euclidean box contributes to integrals. Values on the ends
can be used to parametrize the complete horizontal paths. -/
structure StripChart (μ : Measure X) where
  piece : Set X
  length : ℝ
  height : ℝ
  length_pos : 0 < length
  height_pos : 0 < height
  cylinder : Bool
  coord : ℝ × ℝ → X
  inj : InjOn coord (Ioo 0 length ×ˢ Ioo 0 height)
  seam : cylinder = true → ∀ y ∈ Ioo 0 height, coord (0,y) = coord (length,y)
  mp : MeasurePreserving coord
    ((volume.restrict (Ioo 0 length)).prod (volume.restrict (Ioo 0 height)))
    (μ.restrict piece)

namespace StripChart
variable (B : StripChart μ)

/-- Integral of the speed along a horizontal segment. -/
def lineIntegral (h : X → ℝ) (y : ℝ) : ℝ :=
  ∫ x in Ioo 0 B.length, h (B.coord (x,y))

/-- The almost-everywhere comparison of the image of a horizontal with
its original length. The conditional integrability premise is supplied
by Fubini, so exceptional nonintegrable slices can be ignored. -/
def LineBound (h : X → ℝ) (δ : ℝ) : Prop :=
  ∀ᵐ y ∂volume.restrict (Ioo 0 B.height),
    IntegrableOn (fun x => h (B.coord (x,y))) (Ioo 0 B.length) →
    (if B.cylinder then B.length else B.length - 2*δ) ≤ B.lineIntegral h y

theorem fubini (ih : Integrable h μ) :
    (∫ x in B.piece, h x ∂μ) = ∫ y in Ioo 0 B.height, B.lineIntegral h y := by
  have int := B.mp.integrable_comp_of_integrable ih.restrict
  have hh := ih.restrict (s := B.piece)
  rw [← B.mp.map_eq] at hh ⊢
  rw [integral_map B.mp.measurable.aemeasurable hh.aestronglyMeasurable]
  exact integral_prod_symm (h ∘ B.coord) int

theorem area [IsFiniteMeasure μ] : μ.real B.piece = B.height * B.length := by
  have t := B.fubini (integrable_const (1 : ℝ))
  unfold lineIntegral at t
  simpa only [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo,sub_zero,
    max_eq_left B.length_pos.le,max_eq_left B.height_pos.le] using t

/-- Integrate the comparison over the transverse interval, paying the
homotopy error only for rectangles. -/
theorem horizontal_estimate [IsFiniteMeasure μ] (ih : Integrable h μ)
    (line : B.LineBound h δ) (long : B.cylinder = false → 2 * δ ≤ ε * B.length) :
    μ.real B.piece * (if B.cylinder then 1 else 1 - ε) ≤ ∫ x in B.piece, h x ∂μ := by
  have int := B.mp.integrable_comp_of_integrable ih.restrict
  let r : ℝ := if B.cylinder then 1 else 1 - ε
  have bound : (fun _ => B.length * r) ≤ᵐ[volume.restrict (Ioo 0 B.height)]
      B.lineIntegral h := by
    filter_upwards [line,int.prod_left_ae] with y hy hi
    refine le_trans ?_ (hy hi)
    change B.length * r ≤ _
    unfold r
    cases e : B.cylinder
    · simp
      nlinarith [long e]
    · simp
  have t := integral_mono_ae (integrable_const _) int.integral_prod_right bound
  rw [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left B.height_pos.le,
    smul_eq_mul,← mul_assoc] at t
  rw [B.area,B.fubini ih]
  exact t

end StripChart

/-- A finite decomposition modulo null boundaries. The lower bound on
length is only imposed on the nonperiodic pieces. -/
structure LongDecomposition (μ : Measure X) (L : ℝ) where
  ι : Type
  [finite : Fintype ι]
  chart : ι → StripChart μ
  measurable : ∀ i, NullMeasurableSet (chart i).piece μ
  disjoint : Pairwise fun i j => AEDisjoint μ (chart i).piece (chart j).piece
  cover : (⋃ i, (chart i).piece) =ᵐ[μ] univ
  long : ∀ i, (chart i).cylinder = false → L ≤ (chart i).length

attribute [instance] LongDecomposition.finite

/-- The geometric input to the area argument, before doing the transverse
integration. The bound on the two endpoint tracks is uniform in `L`. -/
def LongRectangles (μ : Measure X) (h : X → ℝ) (δ : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ D : LongDecomposition μ L, ∀ i, (D.chart i).LineBound h δ

theorem LongRectangles.arbitrarilyFine [IsFiniteMeasure μ] (rect : LongRectangles μ h δ)
    (ih : Integrable h μ) : ArbitrarilyFine μ h := by
  intro η pos
  let ε := η / 2
  have he : 0 < ε := half_pos pos
  let L := max 1 (2 * δ / ε)
  obtain ⟨D,line⟩ := rect L (lt_of_lt_of_le one_pos (le_max_left _ _))
  refine ⟨ε,he,half_lt_self pos,⟨{
    ι := D.ι
    piece := fun i => (D.chart i).piece
    cylinder := fun i => (D.chart i).cylinder
    measurable := D.measurable
    disjoint := D.disjoint
    cover := D.cover
    lower := fun i => (D.chart i).horizontal_estimate ih (line i) ?_
  }⟩⟩
  intro hc
  rw [mul_comm ε,← div_le_iff₀ he]
  exact (le_max_right _ _).trans (D.long i hc)

section Homotopy

variable [TopologicalSpace X] {Y : Type*} [MetricSpace Y]
  {f g : C(X,Y)} {a b : X} {d : ℝ}

omit [MeasurableSpace X] in
/-- Close the comparison path by following the homotopy at its two ends.
The resulting path is homotopic relative to both endpoints to the reference
path. For a loop, this is the usual change of base point by conjugation. -/
theorem endpoint_homotopy (H : f.Homotopy g) (p : Path a b) :
    (p.map f.continuous).Homotopic
      (((H.evalAt a).trans (p.map g.continuous)).trans (H.evalAt b).symm) := by
  have square := Path.Homotopic.map_trans_evalAt H p
  have edge := square.hcomp (Path.Homotopic.refl (H.evalAt b).symm)
  have cancel := (Path.Homotopic.refl (p.map f.continuous)).hcomp
    (Path.Homotopic.trans_symm (H.evalAt b))
  exact (Path.Homotopic.trans_refl _).symm.trans
    (cancel.symm.trans ((Path.Homotopic.trans_assoc _ _ _).symm.trans edge))

omit [MeasurableSpace X] in
/-- A shortest segment in its relative homotopy class loses at most twice
the bound on the endpoint tracks. The inequality for the image length
may be supplied by absolute continuity on almost every horizontal. -/
theorem rectangle_length (H : f.Homotopy g) (p : Path a b) (hd : 0 ≤ δ)
    (move : ∀ x, (H.evalAt x).length ≤ ENNReal.ofReal δ)
    (minimizes : ∀ q : Path (f a) (f b), (p.map f.continuous).Homotopic q →
      ENNReal.ofReal L ≤ q.length)
    (nonneg : 0 ≤ d) (image : (p.map g.continuous).length ≤ ENNReal.ofReal d) :
    L - 2 * δ ≤ d := by
  have t := minimizes _ (endpoint_homotopy H p)
  rw [Path.length_trans,Path.length_trans,Path.length_symm] at t
  have le := t.trans (add_le_add (add_le_add (move a) image) (move b))
  rw [← ENNReal.ofReal_add hd nonneg,← ENNReal.ofReal_add (add_nonneg hd nonneg) hd,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hd nonneg) hd)] at le
  linarith

omit [MeasurableSpace X] in
/-- A shortest loop in its free homotopy class has no endpoint loss.
Free homotopy is expressed by conjugation with a path to the new base point. -/
theorem cylinder_length (H : f.Homotopy g) (p : Path a a)
    (minimizes : ∀ (z : Y) (q : Path z z) (r : Path (f a) z),
      (p.map f.continuous).Homotopic ((r.trans q).trans r.symm) →
      ENNReal.ofReal L ≤ q.length)
    (nonneg : 0 ≤ d) (image : (p.map g.continuous).length ≤ ENNReal.ofReal d) :
    L ≤ d := by
  exact (ENNReal.ofReal_le_ofReal_iff nonneg).mp
    ((minimizes _ _ _ (endpoint_homotopy H p)).trans image)

namespace StripChart

variable (B : StripChart μ)

/-- The path follows the whole coordinate segment, including the endpoints.
The speed integral dominates the competitor's metric length. -/
def ImageControl (h : X → ℝ) (g : C(X,Y)) (y : ℝ) (p : Path a b) : Prop :=
  (∀ t : unitInterval, p t = B.coord (B.length * t.val,y)) ∧
  0 ≤ B.lineIntegral h y ∧ (p.map g.continuous).length ≤ ENNReal.ofReal (B.lineIntegral h y)

/-- Geometric hypotheses for the horizontal comparison. In the cylinder
case the path is a loop, so comparisons are made in the free homotopy
class. In a rectangle the two endpoints are fixed in the comparison. -/
def ShortestHorizontals (h : X → ℝ) (f g : C(X,Y)) : Prop :=
  ∀ᵐ y ∂volume.restrict (Ioo 0 B.height),
    IntegrableOn (fun x => h (B.coord (x,y))) (Ioo 0 B.length) →
    if B.cylinder then
      ∃ (a : X) (p : Path a a), B.ImageControl h g y p ∧
        ∀ (z : Y) (q : Path z z) (r : Path (f a) z),
          (p.map f.continuous).Homotopic ((r.trans q).trans r.symm) →
          ENNReal.ofReal B.length ≤ q.length
    else
      ∃ (a b : X) (p : Path a b), B.ImageControl h g y p ∧
        ∀ q : Path (f a) (f b), (p.map f.continuous).Homotopic q →
          ENNReal.ofReal B.length ≤ q.length

theorem lineBound_of_homotopy (H : f.Homotopy g) (hd : 0 ≤ δ)
    (move : ∀ x, (H.evalAt x).length ≤ ENNReal.ofReal δ)
    (shortest : B.ShortestHorizontals h f g) : B.LineBound h δ := by
  filter_upwards [shortest] with y hy
  intro hi
  specialize hy hi
  by_cases hc : B.cylinder = true
  · simp only [ite_eq_left hc] at hy ⊢
    obtain ⟨a,p,image,minimizes⟩ := hy
    exact cylinder_length H p minimizes image.2.1 image.2.2
  · simp only [ite_eq_right hc] at hy ⊢
    obtain ⟨a,b,p,image,minimizes⟩ := hy
    exact rectangle_length H p hd move minimizes image.2.1 image.2.2

end StripChart

/-- The path comparison and Fubini together supply the partitions used
in the area argument. The homotopy and its displacement bound are fixed
while the threshold for rectangle lengths varies. -/
theorem arbitrarilyFine_of_homotopy [IsFiniteMeasure μ] (H : f.Homotopy g)
    (hd : 0 ≤ δ) (move : ∀ x, (H.evalAt x).length ≤ ENNReal.ofReal δ)
    (ih : Integrable h μ)
    (decompose : ∀ L : ℝ, 0 < L → ∃ D : LongDecomposition μ L,
      ∀ i, (D.chart i).ShortestHorizontals h f g) :
    ArbitrarilyFine μ h := by
  have rect : LongRectangles μ h δ := by
    intro L hL
    obtain ⟨D,shortest⟩ := decompose L hL
    exact ⟨D,fun i => (D.chart i).lineBound_of_homotopy H hd move (shortest i)⟩
  exact rect.arbitrarilyFine ih

end Homotopy

variable [IsProbabilityMeasure μ]

/-- The distortion and area hypotheses give the integrability required
by Fubini from just almost-everywhere measurability of horizontal speed. -/
theorem integrable_horizontal_of_distortion (hK : 0 < K)
    (area : (∫ x, J x ∂μ) = 1 / K) (mh : AEMeasurable h μ)
    (speed : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ n x)
    (qc : ∀ᵐ x ∂μ, n x ^ 2 ≤ L * J x) : Integrable h μ := by
  have ij : Integrable J μ := by
    by_contra bad
    exact (one_div_pos.mpr hK).ne ((integral_undef bad).symm.trans area)
  apply ((ij.const_mul L).add (integrable_const (1 : ℝ))).mono' mh.aestronglyMeasurable
  filter_upwards [speed,qc] with x hx qx
  rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
  change h x ≤ L * J x + 1
  nlinarith [hx.2,sq_nonneg (n x - 1)]

/-- Combined geometric and analytic reduction of the extremality estimate.
The remaining geometric input is a family of decompositions with shortest
reference horizontals and the speed bound for the competitor on those paths. -/
theorem extremality_of_homotopy [TopologicalSpace X] {Y : Type*} [MetricSpace Y]
    {f g : C(X,Y)} (H : f.Homotopy g)
    (hd : 0 ≤ δ) (move : ∀ x, (H.evalAt x).length ≤ ENNReal.ofReal δ)
    (decompose : ∀ T : ℝ, 0 < T → ∃ D : LongDecomposition μ T,
      ∀ i, (D.chart i).ShortestHorizontals h f g)
    (hK : 0 < K) (area : (∫ x, J x ∂μ) = 1 / K) (mh : AEMeasurable h μ)
    (speed : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ n x)
    (qc : ∀ᵐ x ∂μ, n x ^ 2 ≤ L * J x) :
    K ≤ L ∧ (L = K → ∀ᵐ x ∂μ, h x = 1 ∧ n x = 1 ∧ n x ^ 2 = K * J x) := by
  have ih := integrable_horizontal_of_distortion hK area mh speed qc
  exact extremality hK area speed qc (arbitrarilyFine_of_homotopy H hd move ih decompose)

end Teichmuller.Hubbard
