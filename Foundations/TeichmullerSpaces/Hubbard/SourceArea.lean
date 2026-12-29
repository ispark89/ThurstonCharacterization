/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.AtlasArea
public import Foundations.TeichmullerSpaces.Hubbard.AreaClass

@[expose] public section
/-! # From the regular atlas to the packing definition of flat area

Compute the natural measure in every holomorphic chart by changing
variables on the countable disjoint pieces. The coefficient is zero on
the omitted points by the extension convention. On a compact surface
a disjoint refinement of a finite atlas attains the defining supremum
on every Borel set.
-/
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
open RiemannSurface.Flat

variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P}

omit [T2Space X] in
private theorem natural_change_of_variables (e : Coordinate X)
    {D A : Set ℂ} {f : ℂ → X} (od : IsOpen D)
    (nf : NaturalDevelopment q D f) (jf : InjOn f D)
    (ma : MeasurableSet A) (sa : A ⊆ D) (src : MapsTo f A e.val.source) :
    MeasurableSet ((e.val ∘ f) '' A) ∧
    (∫⁻ z in (e.val ∘ f) '' A, ENNReal.ofReal ‖q.coeff e z‖) = volume A := by
  let g := e.val ∘ f
  let F (z : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ
  have dg (z : ℂ) (hz : z ∈ A) : DifferentiableAt ℂ g z :=
    (analyticAt_chart_comp od nf.hol (sa hz) e (src hz)).differentiableAt
  have inj : InjOn g A := e.val.injOn.comp (jf.mono sa) src
  have df (z : ℂ) (hz : z ∈ A) : HasFDerivWithinAt g (F z) A z :=
    ((dg z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  refine ⟨ma.image_of_continuousOn_injOn
    (fun z hz => (dg z hz).continuousAt.continuousWithinAt) inj,?_⟩
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ma df inj]
  calc
    _ = ∫⁻ _ : ℂ in A, (1 : ℝ≥0∞) := by
      apply setLIntegral_congr_fun ma
      intro z hz
      have det : (F z).det = ‖deriv g z‖^2 := by
        rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two,
          ← normSq_eq_norm_sq]
        simp [F,LinearMap.toMatrix_apply,coe_basisOneI,coe_basisOneI_repr,normSq_apply]
      have eq : ‖q.coeff e (g z)‖ * ‖deriv g z‖ ^ 2 = 1 := by
        simpa only [g,Function.comp_apply,norm_mul,norm_pow,norm_one] using congrArg norm (nf.unit z (sa hz) e (src hz))
      change ENNReal.ofReal |(F z).det| * ENNReal.ofReal ‖q.coeff e (g z)‖ = 1
      rw [det,abs_of_nonneg (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _),
        mul_comm,eq,ENNReal.ofReal_one]
    _ = _ := by simp

private theorem measurable_local_preimage {Y : Type} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {D : Set ℂ} {g : ℂ → Y} {V : Set Y}
    (cg : ContinuousOn g D) (md : MeasurableSet D) (mv : MeasurableSet V) :
    MeasurableSet (g ⁻¹' V ∩ D) := by
  classical
  let G := D.piecewise g (fun _ => g 0)
  have m : Measurable G := cg.measurable_piecewise continuousOn_const md
  have eq : g ⁻¹' V ∩ D = G ⁻¹' V ∩ D := by
    ext z
    by_cases h : z ∈ D <;> simp [G,h]
  rw [eq]
  exact (mv.preimage m).inter md

namespace StretchAtlas
variable {K : ℝ} {h : X ≃ₜ Z} {pos : 0 < K} (C : StretchAtlas q h pos)
  [MeasurableSpace X] [BorelSpace X]

/-- The measure obtained from countably many developments has the
correct quadratic density in *every* atlas chart. -/
theorem source_chart_lintegral (e : Coordinate X) {s : Set ℂ} (ms : MeasurableSet s)
    (st : s ⊆ e.val.target) :
    C.sourceArea (e.val.symm '' s) = ∫⁻ z in s, ENNReal.ofReal ‖q.coeff e z‖ := by
  classical
  let S := e.val.symm '' s
  have mS : MeasurableSet S := ms.image_of_continuousOn_injOn
    (e.val.continuousOn_symm.mono st) (e.val.symm.injOn.mono st)
  have sub : S ⊆ e.val.source := image_subset_iff.mpr fun _ h => e.val.map_target (st h)
  let A (i : ℕ) := C.f i ⁻¹' S ∩ C.piece i
  let T (i : ℕ) := (e.val ∘ C.f i) '' A i
  have ma (i) : MeasurableSet (A i) := measurable_local_preimage
    ((C.nat i).hol.continuousOn.mono (C.piece_sub i)) (C.measurable_piece i) mS
  have data (i) : MeasurableSet (T i) ∧
      (∫⁻ z in T i, ENNReal.ofReal ‖q.coeff e z‖) = volume (A i) :=
    natural_change_of_variables e (C.op i) (C.nat i) (C.inj i) (ma i)
      (inter_subset_right.trans (C.piece_sub i)) (fun _ hx => sub hx.1)
  have disj : Pairwise (Function.onFun Disjoint T) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have e' := e.val.injOn (sub hy.1) (sub hx.1) eq
    exact Set.disjoint_left.mp (C.pieces_disjoint ne) ⟨x,hx.2,rfl⟩ ⟨y,hy.2,e'⟩
  have subT : (⋃ i, T i) ⊆ s := by
    apply iUnion_subset
    rintro i _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,ez⟩ := hx.1
    change e.val (C.f i x) ∈ s
    rw [← ez,e.val.right_inv (st hz)]
    exact hz
  have missing (z : ℂ) (hz : z ∈ s) (out : z ∉ ⋃ i, T i) : q.coeff e z = 0 := by
    have bad : e.val.symm z ∈ singularSet q := by
      by_contra hbad
      have mem : e.val.symm z ∈ ⋃ i, C.f i '' C.piece i := by rw [C.pieces_cover]; exact hbad
      obtain ⟨i,x,hx,ex⟩ := mem_iUnion.mp mem
      refine out (mem_iUnion.mpr ⟨i,x,⟨⟨z,hz,ex.symm⟩,hx⟩,?_⟩)
      rw [Function.comp_apply,ex,e.val.right_inv (st hz)]
    rcases bad with marked|zero
    · exact q.zero_off e _ (.inr marked)
    · simpa only [e.val.right_inv (st hz)] using unmarkedZeros_coeff_zero q zero e
        (e.val.map_target (st hz))
  let w := fun z => ENNReal.ofReal ‖q.coeff e z‖
  have eq : s.indicator w = (⋃ i, T i).indicator w := by
    ext z
    by_cases hz : z ∈ ⋃ i, T i
    · rw [indicator_of_mem hz,indicator_of_mem (subT hz)]
    rw [indicator_of_notMem hz]
    by_cases mem : z ∈ s
    · simp [w,mem,missing z mem hz]
    · rw [indicator_of_notMem mem]
  rw [C.source_apply mS,← lintegral_indicator ms,eq,
    lintegral_indicator (MeasurableSet.iUnion (fun i => (data i).1)),
    lintegral_iUnion (fun i => (data i).1) disj]
  exact tsum_congr fun i => (data i).2.symm

theorem source_natural_area : NaturalArea q C.sourceArea := by
  apply NaturalArea.of_lintegral
  exact fun x _ ms sub => C.source_chart_lintegral ⟨chartAt ℂ x,chart_mem_atlas _ _⟩ ms sub

theorem source_chart (e : Coordinate X) {s : Set ℂ} (ms : MeasurableSet s)
    (st : s ⊆ e.val.target) :
    C.sourceArea.real (e.val.symm '' s) = ∫ z in s, ‖q.coeff e z‖ := by
  have int := (q.integrable e).mono_set st
  rw [measureReal_def,C.source_chart_lintegral e ms st]
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    int.aestronglyMeasurable).symm

variable [CompactSpace X]

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
private theorem finite_chart_partition {U : Set X} (mu : MeasurableSet U) :
    ∃ (n : ℕ) (a : Fin n → Coordinate X) (s : Fin n → Set ℂ),
      (∀ i, MeasurableSet (s i) ∧ s i ⊆ (a i).val.target ∧ (a i).val.symm '' s i ⊆ U) ∧
      (∀ i j, i ≠ j → Disjoint ((a i).val.symm '' s i) ((a j).val.symm '' s j)) ∧
      (⋃ i, (a i).val.symm '' s i) = U := by
  classical
  obtain ⟨F,_,sub⟩ := isCompact_univ.elim_nhds_subcover (fun x : X => (chartAt ℂ x).source)
    (fun x _ => (chartAt ℂ x).open_source.mem_nhds (mem_chart_source _ x))
  let n := Fintype.card ↥F
  let e := Fintype.equivFin ↥F
  let a : Fin n → Coordinate X := fun i =>
    ⟨chartAt ℂ (e.symm i).val,chart_mem_atlas _ _⟩
  let W (i : Fin n) := U ∩ (a i).val.source
  let V := disjointed W
  have vu (i) : V i ⊆ U := (disjointed_subset W i).trans inter_subset_left
  have vi (i) : V i ⊆ (a i).val.source := (disjointed_subset W i).trans inter_subset_right
  have mw (i) : MeasurableSet (W i) := mu.inter (a i).val.open_source.measurableSet
  have mv (i) : MeasurableSet (V i) := by
    rw [show V = disjointed W from rfl,disjointed_apply,Finset.sup_eq_iSup]
    exact (mw i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => mw j)
  have cover : (⋃ i, V i) = U := by
    refine Subset.antisymm (iUnion_subset vu) ?_
    rw [show V = disjointed W from rfl,iUnion_disjointed]
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (sub (mem_univ x))
    exact mem_iUnion.mpr ⟨e ⟨y,hy⟩,hx,by simpa [a] using hxy⟩
  let s (i : Fin n) := (a i).val.symm ⁻¹' V i ∩ (a i).val.target
  have ms (i) : MeasurableSet (s i) := measurable_local_preimage
    (a i).val.continuousOn_symm (a i).val.open_target.measurableSet (mv i)
  have eq (i) : (a i).val.symm '' s i = V i := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ hz => hz.1) ?_
    intro x hx
    have src := vi i hx
    refine ⟨(a i).val x,⟨?_,(a i).val.map_source src⟩,(a i).val.left_inv src⟩
    exact (show (a i).val.symm ((a i).val x) ∈ V i by rw [(a i).val.left_inv src]; exact hx)
  refine ⟨n,a,s,fun i => ⟨ms i,inter_subset_right,by rw [eq]; exact vu i⟩,?_,?_⟩
  · intro i j ne
    rw [eq,eq]
    exact disjoint_disjointed W ne
  · simp_rw [eq]
    exact cover

/-- The sum of the flat coordinate measures is finite, via an ordinary
finite atlas and integrability of each coefficient. -/
theorem source_finite : IsFiniteMeasure C.sourceArea := by
  obtain ⟨n,e,s,valid,_,cov⟩ := finite_chart_partition (MeasurableSet.univ (α := X))
  constructor
  rw [← cov]
  apply (measure_iUnion_fintype_le _ _).trans_lt
  rw [ENNReal.sum_lt_top]
  intro i _
  rw [C.source_chart_lintegral (e i) (valid i).1 (valid i).2.1]
  exact ((q.integrable (e i)).mono_set (valid i).2.1).setLIntegral_lt_top

private theorem packed_integral {n : ℕ} {U : Set X}
    (e : Fin n → Coordinate X) (s : Fin n → Set ℂ)
    (valid : ∀ i, MeasurableSet (s i) ∧ s i ⊆ (e i).val.target ∧ (e i).val.symm '' s i ⊆ U)
    (sep : ∀ i j, i ≠ j → Disjoint ((e i).val.symm '' s i) ((e j).val.symm '' s j)) :
    C.sourceArea.real (⋃ i, (e i).val.symm '' s i) =
      ∑ i, ∫ z in s i, ‖q.coeff (e i) z‖ := by
  let : IsFiniteMeasure C.sourceArea := C.source_finite
  have m (i) : MeasurableSet ((e i).val.symm '' s i) :=
    (valid i).1.image_of_continuousOn_injOn
      ((e i).val.continuousOn_symm.mono (valid i).2.1)
      ((e i).val.symm.injOn.mono (valid i).2.1)
  rw [measureReal_iUnion_fintype (fun i j ne => sep i j ne) m]
  exact Finset.sum_congr rfl fun i _ => C.source_chart _ (valid i).1 (valid i).2.1

/-- The real-valued packing supremum is attained on every Borel set.
This identifies the atlas measure with the project's original area. -/
theorem source_area_eq {U : Set X} (mu : MeasurableSet U) :
    C.sourceArea.real U = q.area U := by
  let : IsFiniteMeasure C.sourceArea := C.source_finite
  obtain ⟨n,e,s,valid,sep,cov⟩ := finite_chart_partition mu
  unfold QuadraticDifferential.area
  symm
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨n,e,s,valid,sep,?_⟩
    exact (congrArg C.sourceArea.real cov).symm.trans (C.packed_integral e s valid sep)
  · rintro _ ⟨m,b,t,ht,dis,rfl⟩
    rw [← C.packed_integral b t ht dis]
    exact measureReal_mono (iUnion_subset fun i => (ht i).2.2)

/-- A unit-area differential gives the probability measure required
in the horizontal length–area argument. -/
theorem source_probability (area : q.area univ = 1) : IsProbabilityMeasure C.sourceArea :=
  isProbabilityMeasure_iff_real.mpr ((C.source_area_eq MeasurableSet.univ).trans area)

omit [CompactSpace X] in
/-- The comparison chart convention may use the opposite differential. -/
theorem source_opposite : NaturalArea (opposite q) C.sourceArea :=
  NaturalArea.opposite_iff.mpr C.source_natural_area

theorem source_ofReal {U : Set X} (mu : MeasurableSet U) :
    C.sourceArea U = ENNReal.ofReal (q.area U) := by
  let : IsFiniteMeasure C.sourceArea := C.source_finite
  rw [← C.source_area_eq mu,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- In particular the source measure is independent of the chosen
stretch, target and enumeration of the atlas. -/
theorem source_independent {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {L : ℝ} {g : X ≃ₜ Y} {lp : 0 < L} (B : StretchAtlas q g lp) :
    C.sourceArea = B.sourceArea := by
  ext U mu
  rw [C.source_ofReal mu,B.source_ofReal mu]

variable [MeasurableSpace Z] [BorelSpace Z]

theorem scaled_target_finite : IsFiniteMeasure C.targetArea := by
  let : IsFiniteMeasure C.sourceArea := C.source_finite
  constructor
  rw [C.area_preimage MeasurableSet.univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem scaled_target_area {V : Set Z} (mv : MeasurableSet V) :
    C.targetArea.real V = 1/K * q.area (h ⁻¹' V) := by
  rw [← C.source_area_eq (mv.preimage h.continuous.measurable),
    measureReal_def,C.area_preimage mv,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (one_div_pos.mpr pos).le]
  rfl

theorem scaled_target_mass (area : q.area univ = 1) : C.targetArea.real univ = 1/K := by
  rw [C.scaled_target_area MeasurableSet.univ,preimage_univ,area,mul_one]

end StretchAtlas
end Teichmuller.Hubbard
end
