/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.Comparison
public import Foundations.TeichmullerSpaces.Hubbard.NaturalStretch

/-!
# Measure class of a normalized quadratic differential

The natural area formula on Borel subsets of preferred coordinates determines
the null sets of the surface measure. The equivalence below applies to arbitrary
predicates, including predicates without an a priori measurability proof.
-/

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory
open RiemannSurface.Flat
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Hubbard

variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P} {m : Measure X}

/-- The defining chart formula for the natural measure of the differential.
Only Borel sets contained in the target of a preferred chart are tested. -/
def NaturalArea (q : QuadraticDifferential P) (m : Measure X) : Prop :=
  ∀ (x : X) (s : Set ℂ), MeasurableSet s → s ⊆ (chartAt ℂ x).target →
    m.real ((chartAt ℂ x).symm '' s) = ∫ z in s, ‖coeff q x z‖

namespace NaturalArea

/-- The natural area does not depend on which of the two horizontal
conventions is used for the quadratic differential. -/
@[simp] theorem opposite_iff : NaturalArea (opposite q) m ↔ NaturalArea q m := by
  simp [NaturalArea,coeff,opposite]

/-- The same chart condition in terms of the nonnegative Lebesgue integral. -/
theorem of_lintegral
    (density : ∀ (x : X) (s : Set ℂ), MeasurableSet s → s ⊆ (chartAt ℂ x).target →
      m ((chartAt ℂ x).symm '' s) = ∫⁻ z in s, ENNReal.ofReal ‖coeff q x z‖) :
    NaturalArea q m := by
  intro x s ms sub
  let e : Coordinate X := ⟨chartAt ℂ x,chart_mem_atlas _ _⟩
  have ih : IntegrableOn (fun z => ‖coeff q x z‖) s := (q.integrable e).mono_set sub
  unfold Measure.real
  rw [density x s ms sub]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun _ => norm_nonneg _)) ih.aestronglyMeasurable).symm

/-- Any planar null subset of a chart gives a null subset of the surface.
Only this implication requires the measure to be finite for the real-valued
area formula. -/
theorem null_image [IsFiniteMeasure m] (formula : NaturalArea q m) (x : X)
    {s : Set ℂ} (sub : s ⊆ (chartAt ℂ x).target) (zero : volume s = 0) :
    m ((chartAt ℂ x).symm '' s) = 0 := by
  let t := (chartAt ℂ x).target ∩ toMeasurable volume s
  have st : s ⊆ t := subset_inter sub (subset_toMeasurable _ _)
  have mt : MeasurableSet t :=
    (chartAt ℂ x).open_target.measurableSet.inter (measurableSet_toMeasurable _ _)
  have zt : volume t = 0 :=
    measure_mono_null inter_subset_right ((measure_toMeasurable s).trans zero)
  refine measure_mono_null (image_mono st) ?_
  rw [← measureReal_eq_zero_iff,formula x t mt inter_subset_left,
    Measure.restrict_eq_zero.mpr zt,integral_zero_measure]

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X] [ConnectedSpace X]

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) ω X] in
/-- The coefficient is nonzero off the chart image of a finite set. -/
theorem coeff_ae_ne_zero (area : q.area univ = 1) (x : X) :
    ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target → coeff q x z ≠ 0 := by
  let a := chartAt ℂ x
  let e : Coordinate X := ⟨a,chart_mem_atlas _ _⟩
  apply ae_iff.mpr
  refine measure_mono_null ?_ (((finite_singular_of_area area).image a).measure_zero volume)
  intro z hz
  change ¬ (z ∈ a.target → q.coeff e z ≠ 0) at hz
  obtain ⟨ht,zero⟩ := not_imp.mp hz
  have hzero : q.coeff e z = 0 := not_not.mp zero
  let p := a.symm z
  refine ⟨p,?_,a.right_inv ht⟩
  by_cases hp : p ∈ P
  · exact Or.inl hp
  refine Or.inr ⟨hp,?_⟩
  rw [q.overlap _ e p (mem_chart_source _ _) (a.map_target ht) hp]
  have hz' : q.coeff e (e.val p) = 0 := by
    change q.coeff e (a (a.symm z)) = 0
    rw [a.right_inv ht,hzero]
  rw [hz',zero_mul]

omit [IsManifold 𝓘(ℂ) ω X] in
/-- Conversely, a Borel chart subset with zero surface area has zero
Lebesgue measure. Positivity is needed only almost everywhere. -/
theorem null_of_area (formula : NaturalArea q m) (area : q.area univ = 1)
    (x : X) {s : Set ℂ} (ms : MeasurableSet s) (sub : s ⊆ (chartAt ℂ x).target)
    (zero : m ((chartAt ℂ x).symm '' s) = 0) : volume s = 0 := by
  have z : (∫ z in s, ‖coeff q x z‖) = 0 := by
    rw [← formula x s ms sub]
    simp [Measure.real,zero]
  let e : Coordinate X := ⟨chartAt ℂ x,chart_mem_atlas _ _⟩
  have ih : IntegrableOn (fun z => ‖coeff q x z‖) s := (q.integrable e).mono_set sub
  have van := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) ih).mp z
  have ev : ∀ᵐ z : ℂ, z ∉ s := by
    filter_upwards [coeff_ae_ne_zero area x,
      (ae_restrict_iff' ms).mp van] with z hz hzero hs
    exact hz (sub hs) (norm_eq_zero.mp (hzero hs))
  simpa using ae_iff.mp ev

variable [BorelSpace X]

omit [IsManifold 𝓘(ℂ) ω X] in
/-- Pull a surface null set into a chart. The Borel hull on the surface is
taken before applying the natural area formula. -/
theorem null_preimage (formula : NaturalArea q m) (area : q.area univ = 1)
    (x : X) {N : Set X} (zero : m N = 0) :
    volume ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' N) = 0 := by
  classical
  let a := chartAt ℂ x
  let T := toMeasurable m N
  let b := a.target.piecewise a.symm (fun _ => x)
  have mt := a.open_target.measurableSet
  have mb : Measurable b :=
    a.continuousOn_symm.measurable_piecewise continuousOn_const mt
  let s := a.target ∩ b ⁻¹' T
  have ms : MeasurableSet s := mt.inter ((measurableSet_toMeasurable m N).preimage mb)
  have same (z : ℂ) (hz : z ∈ a.target) : b z = a.symm z := by
    simp [b,hz]
  have sub : a.target ∩ a.symm ⁻¹' N ⊆ s := by
    intro z hz
    exact ⟨hz.1,show b z ∈ T by rw [same z hz.1]; exact subset_toMeasurable _ _ hz.2⟩
  have im : a.symm '' s ⊆ T := by
    rintro _ ⟨z,hz,rfl⟩
    rw [← same z hz.1]
    exact hz.2
  exact measure_mono_null sub (formula.null_of_area area x ms inter_subset_left
    (measure_mono_null im ((measure_toMeasurable N).trans zero)))

variable [IsFiniteMeasure m]

omit [IsManifold 𝓘(ℂ) ω X] in
/-- Almost-everywhere equivalence on one preferred coordinate patch, stated
without any regularity requirement on the predicate. -/
theorem ae_chart (formula : NaturalArea q m) (area : q.area univ = 1)
    (x : X) (A : X → Prop) :
    (∀ᵐ t ∂m, t ∈ (chartAt ℂ x).source → A t) ↔
    ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target → A ((chartAt ℂ x).symm z) := by
  let a := chartAt ℂ x
  constructor
  · intro h
    apply ae_iff.mpr
    refine measure_mono_null ?_ (formula.null_preimage area x (ae_iff.mp h))
    intro z hz
    obtain ⟨ht,hz⟩ := not_imp.mp hz
    exact ⟨ht,fun H => hz (H (a.map_target ht))⟩
  · intro h
    let s := {z | ¬ (z ∈ a.target → A (a.symm z))}
    have sub : s ⊆ a.target := fun _ hz => (not_imp.mp hz).1
    apply ae_iff.mpr
    refine measure_mono_null ?_ (formula.null_image x sub (ae_iff.mp h))
    intro t ht
    obtain ⟨hs,ht⟩ := not_imp.mp ht
    refine ⟨a t,?_,a.left_inv hs⟩
    intro hz
    exact ht (by simpa only [a.left_inv hs] using hz (a.map_source hs))

omit [IsManifold 𝓘(ℂ) ω X] in
/-- The preferred source and target charts jointly detect the measure class.
For the reverse implication it suffices to use finitely many pairs centered
at `x` and `g x`, covering the compact source. -/
theorem charts (formula : NaturalArea q m) (area : q.area univ = 1) (g : X ≃ₜ Z)
    (A : X → Prop) :
    (∀ᵐ t ∂m, A t) ↔ ∀ (x : X) (y : Z),
      ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
        g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source → A ((chartAt ℂ x).symm z) := by
  constructor
  · intro h x y
    apply (formula.ae_chart area x (fun t => g t ∈ (chartAt ℂ y).source → A t)).mp
    exact h.mono (fun t ht _ _ => ht)
  · intro h
    let U (x : X) := (chartAt ℂ x).source ∩ g ⁻¹' (chartAt ℂ (g x)).source
    have near (x : X) : U x ∈ 𝓝 x :=
      inter_mem ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source _ _))
        (g.continuous.continuousAt
          ((chartAt ℂ (g x)).open_source.mem_nhds (mem_chart_source _ _)))
    obtain ⟨F,_,cov⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => near x)
    have valid : ∀ᵐ t ∂m, ∀ x ∈ F, t ∈ U x → A t := by
      apply (ae_ball_iff F.countable_toSet).mpr
      intro x _
      have loc := (formula.ae_chart area x (fun t => g t ∈ (chartAt ℂ (g x)).source → A t)).mpr
        (h x (g x))
      exact loc.mono (fun t ht hu => ht hu.1 hu.2)
    filter_upwards [valid] with t ht
    obtain ⟨x,hx,hu⟩ := mem_iUnion₂.mp (cov (mem_univ t))
    exact ht x hx hu

omit [IsManifold 𝓘(ℂ) ω X] in
/-- Construct the comparison input from a chart density formula, the local
differential data, and the total area of the competitor. -/
theorem flatIntegrals (formula : NaturalArea q m) (area : q.area univ = 1)
    {g : X ≃ₜ Z} {H J : X → ℝ} {K : ℝ}
    (read : ∀ (x : X) (y : Z), ∀ᵐ z : ℂ, z ∈ (chartAt ℂ x).target →
      g ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source → Reads q g H J x y z)
    (total : (∫ t, J t ∂m) = 1 / K) :
    FlatIntegrals q g K m H J :=
  ⟨formula.charts area g,read,total⟩

end NaturalArea
end Teichmuller.Hubbard
