/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.TransverseDevelopment
public import Foundations.RiemannSurfaces.Flat.FlatArea

@[expose] public section
/-! # Finite area and vertical escape

An injective regular development cannot contain a positive transverse
measure of full half-lines while taking values in a compact subset
of the target. The target need not be compact. In particular this
argument applies to the trapped region of a cyclic cover once the
no-return (injectivity) argument has been supplied.
-/
open Complex Surface Surface.FiniteType Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace RiemannSurface.Flat
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X}

omit [T2Space X] in
/-- A regular natural-coordinate development preserves two-dimensional
area. For an injective measurable subset whose image is compactly
contained, its Euclidean measure is finite. -/
theorem NaturalDevelopment.measure_lt_top_of_compact_image
    {q : QuadraticDifferential P} {D s : Set ℂ} {f : ℂ → X} {K : Set X}
    (nd : NaturalDevelopment q D f) (op : IsOpen D) (ms : MeasurableSet s) (sd : s ⊆ D)
    (kc : IsCompact K) (maps : MapsTo f s K) (inj : InjOn f s) :
    (volume : Measure ℂ) s < (⊤ : ℝ≥0∞) := by
  have eq (z : ℂ) (hz : z ∈ s) (e : Coordinate X) (he : f z ∈ e.val.source) :
      (1:ℝ) = ‖q.coeff e (e.val (f z))‖ * ‖deriv (e.val ∘ f) z‖^2 := by
    have h := congrArg norm (nd.unit z (sd hz) e he)
    simpa only [norm_mul,norm_pow,norm_one] using h.symm
  have int := integrableOn_of_compact_image q kc ms maps
    (fun z hz => nd.hol.mdifferentiableAt (op.mem_nhds (sd hz))) inj eq
  simpa using int

/-- The Euclidean area of full upper half-lines above a possibly
nonmeasurable subset of the real axis. Using outer measure avoids a
separate measurability assumption on the exceptional base points. -/
theorem vertical_half_lines_null_of_finite_measure {E : Set ℝ} {W : Set ℂ}
    (fin : (volume : Measure ℂ) W < (⊤ : ℝ≥0∞))
    (inc : ∀ x ∈ E, ∀ t > (0:ℝ), (x:ℂ) + (t:ℂ)*I ∈ W) :
    (volume : Measure ℝ) E = 0 := by
  let T := Complex.measurableEquivRealProd ⁻¹' (E ×ˢ Ioi (0:ℝ))
  have sub : T ⊆ W := by
    intro z hz
    have h : z.re ∈ E ∧ 0 < z.im := hz
    have eq : (z.re:ℂ) + (z.im:ℂ)*I = z := by
      apply Complex.ext <;> simp
    rw [← eq]
    exact inc _ h.1 _ h.2
  have meas : (volume : Measure ℂ) T = (volume : Measure ℝ) E * (⊤ : ℝ≥0∞) := by
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
    change (volume.prod volume) (E ×ˢ Ioi (0:ℝ)) = _
    rw [Measure.prod_prod,Real.volume_Ioi]
  by_contra h
  have lt := (measure_mono sub).trans_lt fin
  rw [meas,ENNReal.mul_top h] at lt
  exact (lt_irrefl _ lt)

/-- For every open planar domain, the points whose entire compact
vertical segment back to the real axis is in the domain form an open set
in the positive half-plane. This is the pre-exit parameter domain. -/
def verticalPreExit (c : ℝ) (D : Set ℂ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < c ∧ 0 < z.im ∧
    ∀ t ∈ Icc 0 z.im, (z.re:ℂ) + (t:ℂ)*I ∈ D}

theorem verticalPreExit_subset {c : ℝ} {D : Set ℂ} :
    verticalPreExit c D ⊆ D := by
  intro z hz
  have h := hz.2.2.2 z.im ⟨hz.2.2.1.le,le_rfl⟩
  convert h using 1
  apply Complex.ext <;> simp

theorem verticalPreExit_open {c : ℝ} {D : Set ℂ} (op : IsOpen D) :
    IsOpen (verticalPreExit c D) := by
  rw [Metric.isOpen_iff]
  intro z hz
  let S := (fun t : ℝ => (z.re:ℂ) + (t:ℂ)*I) '' Icc 0 z.im
  have ks : IsCompact S := isCompact_Icc.image (continuous_const.add (continuous_ofReal.mul continuous_const))
  have sub : S ⊆ D := by
    rintro _ ⟨t,ht,rfl⟩
    exact hz.2.2.2 t ht
  obtain ⟨δ,hδ,ds⟩ := ks.exists_thickening_subset_open op sub
  let r := min (δ/3) (min (z.re/2) (min ((c-z.re)/2) (z.im/2)))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by linarith [hz.1])
    (lt_min (by linarith [hz.2.1]) (by linarith [hz.2.2.1])))
  have rd : r ≤ δ/3 := min_le_left _ _
  have rx : r ≤ z.re/2 := (min_le_right _ _).trans (min_le_left _ _)
  have rc : r ≤ (c-z.re)/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ri : r ≤ z.im/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r,hr,?_⟩
  intro w hw
  have hdist : ‖w-z‖ < r := by simpa [Metric.mem_ball,dist_eq_norm] using hw
  have hre : |w.re-z.re| < r := by simpa only [sub_re] using (Complex.abs_re_le_norm (w-z)).trans_lt hdist
  have him : |w.im-z.im| < r := by simpa only [sub_im] using (Complex.abs_im_le_norm (w-z)).trans_lt hdist
  have re := abs_lt.mp hre
  have im := abs_lt.mp him
  have wn : 0 < w.im := by linarith [hz.2.2.1]
  refine ⟨by linarith [hz.1],by linarith [hz.2.1],wn,?_⟩
  intro t ht
  let s := min t z.im
  have sm : s ∈ Icc 0 z.im := ⟨le_min ht.1 hz.2.2.1.le,min_le_right _ _⟩
  apply ds
  refine Metric.mem_thickening_iff.mpr
    ⟨(z.re:ℂ)+(s:ℂ)*I,⟨s,sm,rfl⟩,?_⟩
  rw [dist_eq_norm]
  have rr : |(((w.re:ℂ)+(t:ℂ)*I)-((z.re:ℂ)+(s:ℂ)*I)).re| < r := by
    simpa [sub_re,add_re,mul_re] using hre
  have ii : |(((w.re:ℂ)+(t:ℂ)*I)-((z.re:ℂ)+(s:ℂ)*I)).im| < r := by
    simp only [sub_im,add_im,mul_im,ofReal_re,ofReal_im,I_im,I_re,mul_one,mul_zero,add_zero,zero_add]
    dsimp [s]
    rcases le_total t z.im with h|h
    · rw [min_eq_left h,sub_self,abs_zero]
      exact hr
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [ht.2]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

/-- Parameter domain of trajectories before leaving an open trapping
region. We stop at the first exit, rather than allowing a ray that has
already crossed the test curve to return to the region. -/
def trappedDomain (q : QuadraticDifferential P) (A : Cylinder P) (U : Set X) : Set ℂ :=
  verticalPreExit A.c (transverseDomain q A ∩ transverseDevelopment q A ⁻¹' U)

theorem trappedDomain_open (q : QuadraticDifferential P) (A : Cylinder P)
    {U : Set X} (op : IsOpen U) : IsOpen (trappedDomain q A U) :=
  verticalPreExit_open ((transverseDevelopment_natural q A).hol.continuousOn.isOpen_inter_preimage
    (transverseDomain_open q A) op)

/-- Base points with a full forward trajectory inside the trapping region
before any exit. No measurability of this set is assumed. -/
def eternalBases (q : QuadraticDifferential P) (A : Cylinder P) (U : Set X) : Set ℝ :=
  {x | ∀ t > (0:ℝ), (x:ℂ)+(t:ℂ)*I ∈ trappedDomain q A U}

/-- Finite-area escape: trapped eternal trajectories have transverse
measure zero if the pre-exit developing map is injective, and the
trapping region has compact closure. The proof works on noncompact
Riemann surfaces, including cyclic covers. The no-return condition is an
explicit geometric hypothesis, not a new axiom. -/
theorem eternalBases_null (q : QuadraticDifferential P) (A : Cylinder P)
    {U K : Set X} (op : IsOpen U) (kc : IsCompact K) (uk : U ⊆ K)
    (inj : InjOn (transverseDevelopment q A) (trappedDomain q A U)) :
    volume (eternalBases q A U) = 0 := by
  have sub : trappedDomain q A U ⊆ transverseDomain q A := verticalPreExit_subset.trans inter_subset_left
  have map : MapsTo (transverseDevelopment q A) (trappedDomain q A U) K :=
    fun _ hz => uk (verticalPreExit_subset hz).2
  have fin := (transverseDevelopment_natural q A).measure_lt_top_of_compact_image
    (transverseDomain_open q A) (trappedDomain_open q A op).measurableSet sub kc map inj
  exact vertical_half_lines_null_of_finite_measure fin (fun _ hx => hx)

end RiemannSurface.Flat
