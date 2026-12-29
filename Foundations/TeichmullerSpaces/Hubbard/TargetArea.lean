/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.AtlasArea
public import Foundations.TeichmullerSpaces.Hubbard.AreaTransfer

@[expose] public section
/-! # Target density of the transported half-translation atlas

The inverse of a transported parameter is a flat coordinate. The square
of the norm of its derivative transforms as an area density. We extend
by zero outside the chart and at the images of the singularities.
-/
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Function Complex
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard.StretchAtlas
open RiemannSurface.Flat Quasiconformal.Rings

variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P} {K : ℝ} {h : X ≃ₜ Z} {pos : 0 < K}
  (C : StretchAtlas q h pos)
/-- Portion of the y-chart covered by the i-th transported parameter. -/
def patch (y : Z) (i : ℕ) : Set ℂ :=
  (chartAt ℂ y).target ∩ (chartAt ℂ y).symm ⁻¹' (C.g i '' C.E i)

/-- Flat target coordinate, expressed on a preferred chart. -/
def flatCoord (y : Z) (i : ℕ) : ℂ → ℂ :=
  invFunOn (C.g i) (C.E i) ∘ (chartAt ℂ y).symm

theorem open_patch (y : Z) (i : ℕ) : IsOpen (C.patch y i) :=
  (chartAt ℂ y).symm.continuousOn.isOpen_inter_preimage (chartAt ℂ y).open_target
    (C.target_open i)

theorem patch_iff (y : Z) (z : ℂ) : (∃ i, z ∈ C.patch y i) ↔
    z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∉ h '' singularSet q := by
  have e : (chartAt ℂ y).symm z ∉ h '' singularSet q ↔
      (chartAt ℂ y).symm z ∈ ⋃ i, C.g i '' C.E i := by rw [C.target_cover]; rfl
  rw [e,mem_iUnion]
  exact ⟨fun ⟨i,a,b⟩ => ⟨a,i,b⟩,fun ⟨a,i,b⟩ => ⟨i,a,b⟩⟩

theorem flatCoord_spec {y : Z} {i : ℕ} {z : ℂ} (hz : z ∈ C.patch y i) :
    C.flatCoord y i z ∈ C.E i ∧ C.g i (C.flatCoord y i z) = (chartAt ℂ y).symm z :=
  invFunOn_pos hz.2

theorem flatCoord_inj (y : Z) (i : ℕ) : InjOn (C.flatCoord y i) (C.patch y i) :=
  (invFunOn_injOn_image (C.g i) (C.E i)).comp
    ((chartAt ℂ y).symm.injOn.mono inter_subset_left) (fun _ hz => hz.2)

/-- Choose any parameter covering the point. The overlap lemma shows the
result does not depend on this choice. -/
def targetDensity (y : Z) (z : ℂ) : ℝ := by
  classical
  exact if hz : ∃ i, z ∈ C.patch y i then
    ‖deriv (C.flatCoord y hz.choose) z‖ ^ 2 else 0

theorem targetDensity_zero {y : Z} {z : ℂ} (hz : ¬ ∃ i, z ∈ C.patch y i) :
    C.targetDensity y z = 0 := by simp [targetDensity,hz]

theorem targetDensity_nonneg (y : Z) (z : ℂ) : 0 ≤ C.targetDensity y z := by
  unfold targetDensity
  split
  · exact sq_nonneg _
  · exact le_rfl

variable [T2Space Z] [SecondCountableTopology Z] [IsManifold 𝓘(ℂ) ω Z]

theorem flatCoord_diff {y : Z} {i : ℕ} {z : ℂ} (hz : z ∈ C.patch y i) :
    DifferentiableAt ℂ (C.flatCoord y i) z := by
  let : IsManifold 𝓘(ℂ) 1 Z := IsManifold.of_le (n := ω) le_top
  have d := (parameter_inverse (C.open_E i) (C.hol i) (C.target_inj i)).2.1
  have a := (mdifferentiable_chart (I := 𝓘(ℂ)) y).2
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((d.mdifferentiableAt ((C.target_open i).mem_nhds hz.2)).comp z
      (a.mdifferentiableAt ((chartAt ℂ y).open_target.mem_nhds hz.1)))

theorem flatCoord_deriv_ne_zero {y : Z} {i : ℕ} {z : ℂ} (hz : z ∈ C.patch y i) :
    deriv (C.flatCoord y i) z ≠ 0 := by
  let : IsManifold 𝓘(ℂ) 1 Z := IsManifold.of_le (n := ω) le_top
  obtain ⟨t,e⟩ := C.flatCoord_spec hz
  let a := chartAt ℂ y
  have s : C.g i (C.flatCoord y i z) ∈ a.source := e.symm ▸ a.map_target hz.1
  have d : DifferentiableAt ℂ (a ∘ C.g i) (C.flatCoord y i z) :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ)) y).1.mdifferentiableAt (a.open_source.mem_nhds s)).comp _
        ((C.hol i).mdifferentiableAt ((C.open_E i).mem_nhds t)))
  have inv : (a ∘ C.g i) ∘ C.flatCoord y i =ᶠ[𝓝 z] id := by
    filter_upwards [(C.open_patch y i).mem_nhds hz] with w hw
    exact (congrArg a (C.flatCoord_spec hw).2).trans (a.right_inv hw.1)
  have eq := (d.hasDerivAt.comp z (C.flatCoord_diff hz).hasDerivAt).deriv
  rw [inv.deriv_eq,deriv_id] at eq
  intro zero
  rw [zero,mul_zero] at eq
  exact one_ne_zero eq

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X]

omit [T2Space X] in
/-- Half-translations change the derivative at most by sign. -/
theorem flatCoord_overlap {y : Z} {i j : ℕ} {z : ℂ}
    (hi : z ∈ C.patch y i) (hj : z ∈ C.patch y j) :
    ‖deriv (C.flatCoord y i) z‖ = ‖deriv (C.flatCoord y j) z‖ := by
  let u := C.flatCoord y i
  let v := C.flatCoord y j
  obtain ⟨ui,ei⟩ := C.flatCoord_spec hi
  obtain ⟨vj,ej⟩ := C.flatCoord_spec hj
  obtain ⟨a,ha,e⟩ := transported_transition pos h (C.nat i) (C.nat j)
    (C.op i) (C.op j) ui vj (ei.trans ej.symm)
  let f := fun w => v z + a * (w - u z)
  have df : HasDerivAt f a (u z) := by
    simpa [f] using (((hasDerivAt_id' (u z)).sub_const (u z)).const_mul a).const_add (v z)
  have du := (C.flatCoord_diff hi).hasDerivAt
  have dv := df.comp z du
  have inE : (f ∘ u) z ∈ C.E j := by simpa [f,v] using vj
  have same : v =ᶠ[𝓝 z] f ∘ u := by
    filter_upwards [(C.open_patch y i).mem_nhds hi,(C.open_patch y j).mem_nhds hj,
      du.continuousAt.eventually e,dv.continuousAt.eventually ((C.open_E j).eventually_mem inE)]
      with w wi wj ee mem
    exact C.target_inj j (C.flatCoord_spec wj).1 mem
      ((C.flatCoord_spec wj).2.trans ((C.flatCoord_spec wi).2.symm.trans ee))
  have norm : ‖a‖ = 1 := by rcases sq_eq_one_iff.mp ha with rfl|rfl <;> simp
  change ‖deriv u z‖ = ‖deriv v z‖
  rw [(dv.congr_of_eventuallyEq same).deriv,norm_mul,norm,one_mul]

omit [T2Space X] in
theorem targetDensity_eq {y : Z} {i : ℕ} {z : ℂ} (hz : z ∈ C.patch y i) :
    C.targetDensity y z = ‖deriv (C.flatCoord y i) z‖ ^ 2 := by
  have p : ∃ j, z ∈ C.patch y j := ⟨i,hz⟩
  rw [targetDensity,dite_eq_left p,C.flatCoord_overlap p.choose_spec hz]

omit [T2Space X] in
theorem targetDensity_pos (y : Z) (z : ℂ) (hz : z ∈ (chartAt ℂ y).target)
    (reg : (chartAt ℂ y).symm z ∉ h '' singularSet q) : 0 < C.targetDensity y z := by
  obtain ⟨i,hi⟩ := (C.patch_iff _ _).mpr ⟨hz,reg⟩
  rw [C.targetDensity_eq hi]
  exact pow_pos (norm_pos_iff.mpr (C.flatCoord_deriv_ne_zero hi)) _

omit [T2Space X] in
theorem targetDensity_continuousAt {y : Z} {i : ℕ} {z : ℂ} (hz : z ∈ C.patch y i) :
    ContinuousAt (C.targetDensity y) z := by
  have an : AnalyticAt ℂ (C.flatCoord y i) z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (((C.open_patch y i).eventually_mem hz).mono (fun _ h => C.flatCoord_diff h))
  exact (an.deriv.continuousAt.norm.pow 2).congr
    (((C.open_patch y i).eventually_mem hz).mono (fun _ h => (C.targetDensity_eq h).symm))

omit [T2Space X] in
theorem targetDensity_measurable (y : Z) : Measurable (C.targetDensity y) := by
  classical
  let D := ⋃ i, C.patch y i
  have od : IsOpen D := isOpen_iUnion (C.open_patch y)
  have c : ContinuousOn (C.targetDensity y) D := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact (C.targetDensity_continuousAt hi).continuousWithinAt
  have eq : D.piecewise (C.targetDensity y) (fun _ => 0) = C.targetDensity y := by
    funext z
    by_cases hz : z ∈ D
    · exact piecewise_eq_of_mem _ _ _ hz
    · rw [piecewise_eq_of_notMem _ _ _ hz]
      exact (C.targetDensity_zero (fun e => hz (mem_iUnion.mpr e))).symm
  exact eq ▸ c.measurable_piecewise continuousOn_const od.measurableSet

omit [T2Space X] in
/-- Area-density covariance on every chart overlap, including the points
where the density was extended by zero. -/
theorem targetDensity_change (y y' : Z) (z : ℂ) (hz : z ∈ (chartAt ℂ y).target)
    (src : (chartAt ℂ y).symm z ∈ (chartAt ℂ y').source) :
    let change := chartAt ℂ y' ∘ (chartAt ℂ y).symm
    C.targetDensity y z = C.targetDensity y' (change z) * ‖deriv change z‖ ^ 2 := by
  let : IsManifold 𝓘(ℂ) 1 Z := IsManifold.of_le (n := ω) le_top
  let a := chartAt ℂ y
  let b := chartAt ℂ y'
  let t := b ∘ a.symm
  have e : b.symm (t z) = a.symm z := b.left_inv src
  by_cases reg : a.symm z ∈ h '' singularSet q
  · have p : ¬ ∃ i, z ∈ C.patch y i := fun r => ((C.patch_iff y z).mp r).2 reg
    have p' : ¬ ∃ i, t z ∈ C.patch y' i :=
      fun r => ((C.patch_iff _ _).mp r).2 (e.symm ▸ reg)
    dsimp only
    rw [C.targetDensity_zero p,C.targetDensity_zero p',zero_mul]
  obtain ⟨i,hi⟩ := (C.patch_iff _ _).mpr ⟨hz,reg⟩
  have hi' : t z ∈ C.patch y' i := ⟨b.map_source src,
    show b.symm (t z) ∈ C.g i '' C.E i by rw [e]; exact hi.2⟩
  have dt : DifferentiableAt ℂ t z := mdifferentiableAt_iff_differentiableAt.mp
    (((mdifferentiable_chart (I := 𝓘(ℂ)) y').1.mdifferentiableAt (b.open_source.mem_nhds src)).comp z
      ((mdifferentiable_chart (I := 𝓘(ℂ)) y).2.mdifferentiableAt (a.open_target.mem_nhds hz)))
  have same : C.flatCoord y i =ᶠ[𝓝 z] C.flatCoord y' i ∘ t := by
    filter_upwards [(a.continuousAt_symm hz).eventually (b.open_source.eventually_mem src)] with w hw
    exact congrArg (invFunOn (C.g i) (C.E i)) (b.left_inv hw).symm
  have eq := ((C.flatCoord_diff hi').hasDerivAt.comp z dt.hasDerivAt).congr_of_eventuallyEq same
  dsimp only
  rw [C.targetDensity_eq hi,C.targetDensity_eq hi',eq.deriv,norm_mul,mul_pow]

variable [MeasurableSpace Z] [BorelSpace Z]

/-- On a single transported patch the change of variables is the ordinary
planar formula for the injective holomorphic flat coordinate. -/
theorem target_patch_area {y : Z} {i : ℕ} {A : Set ℂ}
    (sub : A ⊆ C.patch y i) (ma : MeasurableSet A) :
    C.targetArea ((chartAt ℂ y).symm '' A) =
      ∫⁻ z in A, ENNReal.ofReal (C.targetDensity y z) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let f := C.flatCoord y i
  have df (z : ℂ) (hz : z ∈ A) : DifferentiableAt ℂ f z := C.flatCoord_diff (sub hz)
  have jf : InjOn f A := (C.flatCoord_inj y i).mono sub
  have sb : f '' A ⊆ C.E i := image_subset_iff.mpr fun _ h => (C.flatCoord_spec (sub h)).1
  have mb : MeasurableSet (f '' A) := ma.image_of_continuousOn_injOn
    (fun z hz => (df z hz).continuousAt.continuousWithinAt) jf
  have im : (chartAt ℂ y).symm '' A = transported pos h (C.f i) '' (f '' A) := by
    rw [image_image]
    exact image_congr (fun _ hz => (C.flatCoord_spec (sub hz)).2.symm)
  rw [im,C.target_natural (C.op i) (C.nat i) (C.inj i) sb mb]
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume ma
    (fun z hz => (df z hz).restrictScalars ℝ |>.hasFDerivAt.hasFDerivWithinAt) jf]
  apply setLIntegral_congr_fun ma
  intro z hz
  dsimp only
  rw [(df z hz).hasDerivAt.complexToReal_fderiv.fderiv,det_eq_jac,C.targetDensity_eq (sub hz)]
  have sq (u : ℂ) : Surface.Weyl.jac (u • (1 : ℂ →L[ℝ] ℂ)) = ‖u‖ ^ 2 := by
    simp [Surface.Weyl.jac,Complex.sq_norm,Complex.normSq_apply]
  rw [sq,abs_of_nonneg (sq_nonneg _)]

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [T2Space Z]
  [SecondCountableTopology Z] [IsManifold 𝓘(ℂ) ω Z] in
/-- The paired area is carried by the regular part, without needing any
bound on the size of the singular set. -/
theorem target_regular_restrict {A : Set Z} (ma : MeasurableSet A) :
    C.targetArea A = C.targetArea (A ∩ (h '' singularSet q)ᶜ) := by
  have op : IsOpen (h '' singularSet q)ᶜ := by
    rw [← C.target_cover]
    exact isOpen_iUnion C.target_open
  rw [C.target_apply ma,C.target_apply (ma.inter op.measurableSet)]
  apply tsum_congr
  intro i
  apply congrArg volume
  ext z
  constructor
  · intro hz
    refine ⟨⟨hz.1,?_⟩,hz.2⟩
    rw [← C.targetPieces_cover]
    exact mem_iUnion.mpr ⟨i,mem_image_of_mem _ hz.2⟩
  exact fun hz => ⟨hz.1.1,hz.2⟩

/-- The area identity holds on all Borel subsets of the preferred
chart. Disjointize the countable flat atlas before summing. -/
theorem target_chart_area (y : Z) {A : Set ℂ} (ma : MeasurableSet A)
    (sub : A ⊆ (chartAt ℂ y).target) :
    C.targetArea ((chartAt ℂ y).symm '' A) =
      ∫⁻ z in A, ENNReal.ofReal (C.targetDensity y z) := by
  let a := chartAt ℂ y
  let U (i : ℕ) := A ∩ C.patch y i
  let B := disjointed U
  have mu (i) : MeasurableSet (U i) := ma.inter (C.open_patch y i).measurableSet
  have mb (i) : MeasurableSet (B i) := MeasurableSet.disjointed mu i
  have ba (i) : B i ⊆ A := (disjointed_subset U i).trans inter_subset_left
  have bt (i) : B i ⊆ a.target := (ba i).trans sub
  have cover : (⋃ i, B i) = A ∩ a.symm ⁻¹' (h '' singularSet q)ᶜ := by
    rw [show B = disjointed U from rfl,iUnion_disjointed]
    ext z
    constructor
    · intro hz
      obtain ⟨i,hA,hi⟩ := mem_iUnion.mp hz
      exact ⟨hA,((C.patch_iff y z).mp ⟨i,hi⟩).2⟩
    · rintro ⟨hA,reg⟩
      obtain ⟨i,hi⟩ := (C.patch_iff y z).mpr ⟨sub hA,reg⟩
      exact mem_iUnion.mpr ⟨i,hA,hi⟩
  have md (i) : MeasurableSet (a.symm '' B i) :=
    (mb i).image_of_continuousOn_injOn (a.symm.continuousOn.mono (bt i))
      (a.symm.injOn.mono (bt i))
  have dj : Pairwise fun i j => Disjoint (a.symm '' B i) (a.symm '' B j) :=
    fun i j ne => (disjoint_disjointed U ne).image a.symm.injOn (bt i) (bt j)
  have equal : (∫⁻ z in A, ENNReal.ofReal (C.targetDensity y z)) =
      ∫⁻ z in ⋃ i, B i, ENNReal.ofReal (C.targetDensity y z) := by
    rw [← lintegral_indicator ma,← lintegral_indicator (MeasurableSet.iUnion mb),cover]
    apply lintegral_congr
    intro z
    by_cases p : a.symm z ∈ h '' singularSet q
    · have zero : C.targetDensity y z = 0 :=
        C.targetDensity_zero fun e => ((C.patch_iff y z).mp e).2 p
      by_cases hA : z ∈ A <;> simp [p,hA,zero]
    · by_cases hA : z ∈ A <;> simp [p,hA]
  have m := ma.image_of_continuousOn_injOn (a.symm.continuousOn.mono sub)
    (a.symm.injOn.mono sub)
  rw [equal,C.target_regular_restrict m,← image_inter_preimage,← cover,image_iUnion,
    measure_iUnion dj md,lintegral_iUnion mb (disjoint_disjointed U)]
  exact tsum_congr fun i => C.target_patch_area
    ((disjointed_subset U i).trans inter_subset_right) (mb i)

/-- The actual target measure of the stretch atlas is represented by
the density in every preferred chart. -/
theorem target_chartDensity : ChartDensity C.targetArea C.targetDensity := by
  classical
  intro y U op sub
  let a := chartAt ℂ y
  let D := a '' U
  have mt : MeasurableSet D := (a.isOpen_image_of_subset_source op sub).measurableSet
  have da : D ⊆ a.target := image_subset_iff.mpr fun _ h => a.map_source (sub h)
  let b := D.piecewise a.symm (fun _ => y)
  have mb : Measurable b :=
    (a.symm.continuousOn.mono da).measurable_piecewise continuousOn_const mt
  have same (z) (hz : z ∈ D) : b z = a.symm z := by simp [b,hz]
  have ae : (a.symm : ℂ → Z) =ᵐ[(volume.restrict D).withDensity
      (fun z => ENNReal.ofReal (C.targetDensity y z))] b :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem mt).mono (fun z hz => (same z hz).symm))
  rw [Measure.map_congr ae]
  ext1 W mw
  let A := b ⁻¹' W ∩ D
  have ma : MeasurableSet A := (mw.preimage mb).inter mt
  have suba : A ⊆ a.target := inter_subset_right.trans da
  have im : a.symm '' A = W ∩ U := by
    ext t
    constructor
    · rintro ⟨z,⟨hz,hD⟩,rfl⟩
      refine ⟨by rw [← same z hD]; exact hz,?_⟩
      obtain ⟨u,hu,rfl⟩ := hD
      rwa [a.left_inv (sub hu)]
    · rintro ⟨ht,hu⟩
      have mem : a t ∈ D := mem_image_of_mem _ hu
      exact ⟨a t,⟨show b (a t) ∈ W by rw [same _ mem,a.left_inv (sub hu)];exact ht,
        mem⟩,a.left_inv (sub hu)⟩
  rw [Measure.restrict_apply mw,Measure.map_apply mb mw,withDensity_apply _ (mw.preimage mb),
    Measure.restrict_restrict (mw.preimage mb),← im]
  exact C.target_chart_area y ma suba


/-- A target density exists with pointwise chart covariance. No
exceptional set is needed for the covariance formula itself. -/
theorem exists_target_density :
    ∃ ρ : Z → ℂ → ℝ, ChartDensity C.targetArea ρ ∧ (∀ y, Measurable (ρ y)) ∧
      (∀ y z, z ∈ (chartAt ℂ y).target →
        (chartAt ℂ y).symm z ∉ h '' singularSet q → 0 < ρ y z) ∧
      ∀ (y y' : Z) (z : ℂ), z ∈ (chartAt ℂ y).target →
        (chartAt ℂ y).symm z ∈ (chartAt ℂ y').source →
        let change := chartAt ℂ y' ∘ (chartAt ℂ y).symm
        ρ y z = ρ y' (change z) * ‖deriv change z‖ ^ 2 :=
  ⟨C.targetDensity,C.target_chartDensity,C.targetDensity_measurable,
    C.targetDensity_pos,C.targetDensity_change⟩

/-- The length conversion factor that is multiplied by the chart speed. -/
def targetLength (y : Z) (z : ℂ) := Real.sqrt (C.targetDensity y z)

omit [T2Space X] [T2Space Z] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem targetLength_sq (y : Z) (z : ℂ) :
    C.targetLength y z ^ 2 = C.targetDensity y z :=
  Real.sq_sqrt (C.targetDensity_nonneg y z)

theorem targetLength_chartDensity :
    ChartDensity C.targetArea (fun y z => C.targetLength y z ^ 2) := by
  simp_rw [C.targetLength_sq]
  exact C.target_chartDensity

section
omit [MeasurableSpace Z] [BorelSpace Z]

omit [T2Space X] in
theorem targetLength_measurable (y : Z) : Measurable (C.targetLength y) :=
  Real.continuous_sqrt.measurable.comp (C.targetDensity_measurable y)

omit [T2Space X] in
theorem targetLength_pos (y : Z) (z : ℂ) (hz : z ∈ (chartAt ℂ y).target)
    (reg : (chartAt ℂ y).symm z ∉ h '' singularSet q) : 0 < C.targetLength y z :=
  Real.sqrt_pos.mpr (C.targetDensity_pos y z hz reg)

omit [T2Space X] in
theorem targetLength_change (y y' : Z) (z : ℂ) (hz : z ∈ (chartAt ℂ y).target)
    (src : (chartAt ℂ y).symm z ∈ (chartAt ℂ y').source) :
    let change := chartAt ℂ y' ∘ (chartAt ℂ y).symm
    C.targetLength y z = C.targetLength y' (change z) * ‖deriv change z‖ := by
  dsimp only [targetLength]
  rw [C.targetDensity_change y y' z hz src,Real.sqrt_mul (C.targetDensity_nonneg _ _),
    Real.sqrt_sq (norm_nonneg _)]

omit [T2Space X] in
theorem targetLength_change_at {y y' t : Z}
    (hy : t ∈ (chartAt ℂ y).source) (hy' : t ∈ (chartAt ℂ y').source) :
    C.targetLength y (chartAt ℂ y t) = C.targetLength y' (chartAt ℂ y' t) *
      ‖deriv (chartAt ℂ y' ∘ (chartAt ℂ y).symm) (chartAt ℂ y t)‖ := by
  have e := C.targetLength_change y y' _ ((chartAt ℂ y).map_source hy)
    (by rwa [(chartAt ℂ y).left_inv hy])
  simpa only [comp_apply,(chartAt ℂ y).left_inv hy] using e

omit [T2Space X] in
theorem targetLength_eq {y : Z} {i : ℕ} {z : ℂ} (hz : z ∈ C.patch y i) :
    C.targetLength y z = ‖deriv (C.flatCoord y i) z‖ := by
  rw [targetLength,C.targetDensity_eq hz,Real.sqrt_sq (norm_nonneg _)]

omit [T2Space Z] [SecondCountableTopology Z] [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem target_parameter_diff {i : ℕ} {y : Z} {z : ℂ} (hz : z ∈ C.E i)
    (hy : C.g i z ∈ (chartAt ℂ y).source) :
    DifferentiableAt ℂ (chartAt ℂ y ∘ C.g i) z := by
  let : IsManifold 𝓘(ℂ) 1 Z := IsManifold.of_le (n := ω) le_top
  exact mdifferentiableAt_iff_differentiableAt.mp
    (((mdifferentiable_chart (I := 𝓘(ℂ)) y).1.mdifferentiableAt
      ((chartAt ℂ y).open_source.mem_nhds hy)).comp z
      ((C.hol i).mdifferentiableAt ((C.open_E i).mem_nhds hz)))

omit [T2Space X] in
/-- A transported parameter has unit speed in the new target length
metric in every target chart that contains the point. -/
theorem targetLength_unit {i : ℕ} {y : Z} {z : ℂ} (hz : z ∈ C.E i)
    (hy : C.g i z ∈ (chartAt ℂ y).source) :
    C.targetLength y (chartAt ℂ y (C.g i z)) * ‖deriv (chartAt ℂ y ∘ C.g i) z‖ = 1 := by
  let a := chartAt ℂ y
  let u := a ∘ C.g i
  have patch : u z ∈ C.patch y i := ⟨a.map_source hy,
    show a.symm (a (C.g i z)) ∈ C.g i '' C.E i by
      rw [a.left_inv hy]; exact mem_image_of_mem _ hz⟩
  have du := (C.target_parameter_diff hz hy).hasDerivAt
  have df := (C.flatCoord_diff patch).hasDerivAt
  have c : ContinuousAt (C.g i) z :=
    (C.hol i).continuousOn.continuousAt ((C.open_E i).mem_nhds hz)
  have same : C.flatCoord y i ∘ u =ᶠ[𝓝 z] id := by
    filter_upwards [(C.open_E i).mem_nhds hz,c.eventually (a.open_source.eventually_mem hy)]
      with w hw hs
    change invFunOn (C.g i) (C.E i) (a.symm (a (C.g i w))) = w
    rw [a.left_inv hs]
    exact (C.target_inj i).leftInvOn_invFunOn hw
  have eq := (df.comp z du).deriv
  rw [same.deriv_eq,deriv_id] at eq
  change C.targetLength y (u z) * ‖deriv (chartAt ℂ y ∘ C.g i) z‖ = 1
  rw [C.targetLength_eq patch,← norm_mul,← eq,norm_one]

omit [T2Space X] in
/-- All transported natural developments, including noninjective
cylinder covers, have the same local length normalization. -/
theorem targetLength_transported {D : Set ℂ} {f : ℂ → X} {y : Z} {z : ℂ}
    (od : IsOpen D) (nf : NaturalDevelopment q D f)
    (hz : z ∈ stretchHomeo pos '' D)
    (hy : transported pos h f z ∈ (chartAt ℂ y).source) :
    let u := chartAt ℂ y ∘ transported pos h f
    DifferentiableAt ℂ u z ∧ C.targetLength y (u z) * ‖deriv u z‖ = 1 := by
  let a := chartAt ℂ y
  let u := a ∘ transported pos h f
  have cover : transported pos h f z ∈ ⋃ i, C.g i '' C.E i := by
    rw [C.target_cover]
    obtain ⟨x,hx,rfl⟩ := hz
    rw [transported_apply]
    exact fun ⟨w,hw,e⟩ => nf.avoids_singularSet hx (h.injective e ▸ hw)
  obtain ⟨i,w,hw,eq⟩ := mem_iUnion.mp cover
  have s : C.g i w ∈ a.source := eq.symm ▸ hy
  obtain ⟨b,sq,e⟩ := transported_transition pos h nf (C.nat i) od (C.op i) hz hw eq.symm
  let v := fun t => w + b * (t - z)
  have vz : v z = w := by simp [v]
  have dv : HasDerivAt v b z := by
    simpa [v] using (((hasDerivAt_id' z).sub_const z).const_mul b).const_add w
  have dg : HasDerivAt (a ∘ C.g i) (deriv (a ∘ C.g i) w) (v z) := by
    rw [vz]
    exact (C.target_parameter_diff hw s).hasDerivAt
  have same : u =ᶠ[𝓝 z] (a ∘ C.g i) ∘ v := e.mono (fun _ ht => congrArg a ht)
  have du := (dg.comp z dv).congr_of_eventuallyEq same
  have norm : ‖b‖ = 1 := by rcases sq_eq_one_iff.mp sq with rfl|rfl <;> simp
  refine ⟨du.differentiableAt,?_⟩
  change C.targetLength y (a (transported pos h f z)) * ‖deriv u z‖ = 1
  rw [du.deriv,norm_mul,norm,mul_one,← eq]
  exact C.targetLength_unit hw s

end
end Teichmuller.Hubbard.StretchAtlas
end
