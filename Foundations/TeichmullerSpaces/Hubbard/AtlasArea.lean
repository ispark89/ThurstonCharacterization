/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.NaturalStretch
public import Mathlib.MeasureTheory.Measure.Sum

@[expose] public section
/-! # Flat area in the horizontal Teichmüller atlas

A countable atlas covers the regular surface. We assign each point to
the first chart containing it and transport these pieces by the stretch.
This realizes both area measures as countable sums of planar measures.
-/
open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory Complex
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
open RiemannSurface.Flat Extremal

variable {K : ℝ}

/-- In the natural coordinates the Jacobian is the reciprocal dilatation. -/
theorem stretch_det (K : ℝ) : (stretch 1 (1/K)).det = 1/K := by
  rw [det_eq_jac]
  simp [Surface.Weyl.jac,stretch_apply]

/-- The change of variables is valid even for outer measure. -/
theorem stretch_area (pos : 0 < K) (A : Set ℂ) :
    volume (stretchHomeo pos '' A) = ENNReal.ofReal (1/K) * volume A := by
  change volume (stretch 1 (1/K) '' A) = _
  rw [Measure.addHaar_image_continuousLinearMap]
  change ENNReal.ofReal |(stretch 1 (1/K)).det| * _ = _
  rw [stretch_det,abs_of_pos (one_div_pos.mpr pos)]

theorem stretch_area_real (pos : 0 < K) (A : Set ℂ) :
    volume.real (stretchHomeo pos '' A) = 1/K * volume.real A := by
  rw [measureReal_def,stretch_area,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (one_div_pos.mpr pos).le]
  rfl

variable {X Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] {P : Set X} {q : QuadraticDifferential P}

/-- A countable family of paired natural parameters. -/
structure StretchAtlas (q : QuadraticDifferential P) (h : X ≃ₜ Z) (pos : 0 < K) where
  D : ℕ → Set ℂ
  f : ℕ → ℂ → X
  op : ∀ n, IsOpen (D n)
  nat : ∀ n, NaturalDevelopment q (D n) (f n)
  inj : ∀ n, InjOn (f n) (D n)
  openImage : ∀ n, IsOpen (f n '' D n)
  cover : (⋃ n, f n '' D n) = (singularSet q)ᶜ
  hol : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (transported pos h (f n)) (stretchHomeo pos '' D n)

namespace StretchAtlas
variable {h : X ≃ₜ Z} {pos : 0 < K} (C : StretchAtlas q h pos)

def g (n : ℕ) := transported pos h (C.f n)
def E (n : ℕ) := stretchHomeo pos '' C.D n

theorem open_E (n : ℕ) : IsOpen (C.E n) := (stretchHomeo pos).isOpenMap _ (C.op n)

theorem target_inj (n : ℕ) : InjOn (C.g n) (C.E n) :=
  transported_injective pos h (C.inj n)

theorem target_open (n : ℕ) : IsOpen (C.g n '' C.E n) := by
  rw [g,E,transported_image]
  exact h.isOpenMap _ (C.openImage n)

theorem target_cover : (⋃ n, C.g n '' C.E n) = (h '' singularSet q)ᶜ := by
  simp only [g,E,transported_image,← image_iUnion,C.cover]
  exact h.toEquiv.image_compl _

/-- Assign points to their first source chart. -/
def piece (n : ℕ) := C.D n \ C.f n ⁻¹' (⋃ j < n, C.f j '' C.D j)

theorem piece_sub (n : ℕ) : C.piece n ⊆ C.D n := sdiff_subset

theorem measurable_piece (n : ℕ) : MeasurableSet (C.piece n) := by
  have op : IsOpen (⋃ j < n, C.f j '' C.D j) :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => C.openImage j
  have m := ((C.nat n).hol.continuousOn.isOpen_inter_preimage (C.op n) op).measurableSet
  have eq (A B : Set ℂ) : A \ (A ∩ B) = A \ B := by ext; simp
  simpa only [piece,eq] using (C.op n).measurableSet.diff m

theorem piece_image (n : ℕ) :
    C.f n '' C.piece n = disjointed (fun j => C.f j '' C.D j) n := by
  rw [disjointed_apply,Finset.sup_eq_iSup]
  simp only [Finset.mem_Iio, iSup_eq_iUnion]
  ext x
  constructor
  · rintro ⟨w,⟨hw,out⟩,rfl⟩
    exact ⟨⟨w,hw,rfl⟩,out⟩
  · rintro ⟨⟨w,hw,rfl⟩,out⟩
    exact ⟨w,⟨hw,out⟩,rfl⟩

theorem pieces_disjoint :
    Pairwise fun i j => Disjoint (C.f i '' C.piece i) (C.f j '' C.piece j) := by
  simp_rw [piece_image]
  exact disjoint_disjointed _

theorem pieces_cover : (⋃ n, C.f n '' C.piece n) = (singularSet q)ᶜ := by
  simp_rw [piece_image]
  rw [iUnion_disjointed,C.cover]

def targetPiece (n : ℕ) := stretchHomeo pos '' C.piece n

theorem targetPiece_image (n : ℕ) :
    C.g n '' C.targetPiece n = h '' (C.f n '' C.piece n) :=
  transported_image pos h _ _

theorem targetPieces_cover : (⋃ n, C.g n '' C.targetPiece n) = (h '' singularSet q)ᶜ := by
  simp_rw [targetPiece_image]
  rw [← image_iUnion,C.pieces_cover]
  exact h.toEquiv.image_compl _

theorem targetPieces_disjoint :
    Pairwise fun i j => Disjoint (C.g i '' C.targetPiece i) (C.g j '' C.targetPiece j) := by
  intro i j ne
  rw [targetPiece_image,targetPiece_image]
  exact Disjoint.image (C.pieces_disjoint ne) h.injective.injOn (subset_univ _) (subset_univ _)

theorem measurable_targetPiece (n : ℕ) : MeasurableSet (C.targetPiece n) := by
  rw [targetPiece, ← Homeomorph.preimage_symm]
  exact (C.measurable_piece n).preimage (stretchHomeo pos).symm.continuous.measurable

theorem targetPiece_area (n : ℕ) :
    volume (C.targetPiece n) = ENNReal.ofReal (1/K) * volume (C.piece n) :=
  stretch_area pos _

/-- Area computed by summing the disjoint chart pieces on the source. -/
def sourceArea [MeasurableSpace X] : Measure X :=
  Measure.sum (fun n => (volume.restrict (C.piece n)).map (C.f n))

/-- The same area construction using the transported target charts. -/
def targetArea [MeasurableSpace Z] : Measure Z :=
  Measure.sum (fun n => (volume.restrict (C.targetPiece n)).map (C.g n))

section
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z]

omit [MeasurableSpace Z] [BorelSpace Z] in
theorem source_apply {A : Set X} (m : MeasurableSet A) :
    C.sourceArea A = ∑' n, volume (C.f n ⁻¹' A ∩ C.piece n) := by
  rw [sourceArea,Measure.sum_apply _ m]
  apply tsum_congr
  intro n
  have c := (C.nat n).hol.continuousOn.mono (C.piece_sub n)
  rw [Measure.map_apply_of_aemeasurable (c.aemeasurable (C.measurable_piece n)) m,
    Measure.restrict_apply' (C.measurable_piece n)]

omit [MeasurableSpace X] [BorelSpace X] in
theorem target_apply {B : Set Z} (m : MeasurableSet B) :
    C.targetArea B = ∑' n, volume (C.g n ⁻¹' B ∩ C.targetPiece n) := by
  rw [targetArea,Measure.sum_apply _ m]
  apply tsum_congr
  intro n
  have c : ContinuousOn (C.g n) (C.targetPiece n) :=
    (C.hol n).continuousOn.mono (image_mono (C.piece_sub n))
  rw [Measure.map_apply_of_aemeasurable (c.aemeasurable (C.measurable_targetPiece n)) m,
    Measure.restrict_apply' (C.measurable_targetPiece n)]

/-- Area scaling for every Borel set on the target. -/
theorem area_preimage {B : Set Z} (m : MeasurableSet B) :
    C.targetArea B = ENNReal.ofReal (1/K) * C.sourceArea (h ⁻¹' B) := by
  rw [C.target_apply m,C.source_apply (m.preimage h.continuous.measurable),
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  have eq : C.g n ⁻¹' B ∩ C.targetPiece n =
      stretchHomeo pos '' (C.f n ⁻¹' (h ⁻¹' B) ∩ C.piece n) := by
    ext z
    constructor
    · rintro ⟨hz,w,hw,rfl⟩
      change transported pos h (C.f n) (stretchHomeo pos w) ∈ B at hz
      rw [transported_apply] at hz
      exact ⟨w,⟨hz,hw⟩,rfl⟩
    · rintro ⟨w,⟨hz,hw⟩,rfl⟩
      refine ⟨?_,w,hw,rfl⟩
      change transported pos h (C.f n) (stretchHomeo pos w) ∈ B
      rw [transported_apply]
      exact hz
  rw [eq,stretch_area]

theorem area_image {A : Set X} (m : MeasurableSet A) :
    C.targetArea (h '' A) = ENNReal.ofReal (1/K) * C.sourceArea A := by
  have im : MeasurableSet (h '' A) := by
    rw [h.image_eq_preimage_symm]
    exact m.preimage h.symm.continuous.measurable
  rw [C.area_preimage im,Set.preimage_image_eq _ h.injective]

theorem area_measure : C.targetArea = ENNReal.ofReal (1/K) • (C.sourceArea.map h) := by
  ext B hb
  rw [C.area_preimage hb,smul_apply,Measure.map_apply h.continuous.measurable hb]
  rfl
end
end StretchAtlas

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic
  MarkedRiemannSurface.connected MarkedRiemannSurface.secondCountable

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {A : Set S} {M N : MarkedRiemannSurface S A} {u : M.X ≃ₜ N.X}

/-- Every nonconformal Teichmüller map admits the countable paired atlas.
The only uncovered points on the target are the images of the finite
source exceptional set. -/
theorem exists_stretch_atlas (tm : TeichmullerMap M N K u) (gt : 1 < K) :
    ∃ q : QuadraticDifferential (M.f '' A), q.area univ = 1 ∧ (singularSet q).Finite ∧
      Nonempty (StretchAtlas q u (zero_lt_one.trans gt)) := by
  obtain ⟨q,area,fin,loc,hol⟩ := natural_atlas_of_teichmuller tm gt
  let R := (singularSet q)ᶜ
  have nonempty : R.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M.X)
    let e := chartAt ℂ x
    have inf := infinite_of_mem_nhds (e x)
      (e.open_target.mem_nhds (e.map_source (mem_chart_source _ _)))
    by_contra emp
    apply inf
    apply (fin.image e).subset
    intro z hz
    exact ⟨e.symm z,by by_contra no; exact emp ⟨e.symm z,no⟩,e.right_inv hz⟩
  let : Nonempty R := nonempty.to_subtype
  choose D f op z0 center nat inj im using fun x : R => loc x.val x.property
  have cover : R ⊆ ⋃ x : R, f x '' D x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,0,z0 _,center _⟩
  obtain ⟨a,ca⟩ := (HereditarilyLindelofSpace.isLindelof R).indexed_countable_subcover
    (fun x => f x '' D x) im cover
  refine ⟨q,area,fin,⟨⟨D ∘ a,f ∘ a,fun n => op _,fun n => nat _,fun n => inj _,
    fun n => im _,Subset.antisymm ?_ ca,fun n => hol _ _ (op _) (nat _)⟩⟩⟩
  apply iUnion_subset
  rintro n _ ⟨z,hz,rfl⟩
  exact (nat (a n)).avoids_singularSet hz

end Teichmuller.Hubbard
end

namespace Teichmuller.Hubbard
open RiemannSurface.Flat Function
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P : Set X} {q : QuadraticDifferential P}

omit [T2Space X] in
/-- On arbitrary measurable subsets two injective natural parameters
assign the same area to the same region. -/
theorem natural_area_agrees {D E A B : Set ℂ} {f g : ℂ → X}
    (od : IsOpen D) (oe : IsOpen E) (nf : NaturalDevelopment q D f)
    (ng : NaturalDevelopment q E g) (jf : InjOn f D) (jg : InjOn g E)
    (sa : A ⊆ D) (sb : B ⊆ E) (ma : MeasurableSet A) (eq : f '' A = g '' B) :
    volume A = volume B := by
  let t := invFunOn g E ∘ f
  have im : t '' A = B := by rw [show t = _ from rfl,Set.image_comp,eq,jg.invFunOn_image sb]
  have inv (x : ℂ) (hx : x ∈ A) : g (t x) = f x := by
    apply invFunOn_eq
    exact image_mono sb (eq ▸ mem_image_of_mem f hx : f x ∈ g '' B)
  have jt : InjOn t A := fun x hx y hy e =>
    jf (sa hx) (sa hy) ((inv x hx).symm.trans ((congrArg g e).trans (inv y hy)))
  have d (x : ℂ) (hx : x ∈ A) : DifferentiableAt ℝ t x ∧ (fderiv ℝ t x).det = 1 := by
    have tx : t x ∈ E := sb (im ▸ mem_image_of_mem t hx)
    obtain ⟨a,ha,ht⟩ := nf.match_germs ng od oe (sa hx) tx (inv x hx).symm
    let r := fun z => t x + a * (z-x)
    have dr : HasDerivAt r a x := by
      simpa [r] using (((hasDerivAt_id' x).sub_const x).const_mul a).const_add (t x)
    have e : t =ᶠ[𝓝 x] r := by
      have m : r x ∈ E := by simpa [r] using tx
      filter_upwards [ht,dr.continuousAt.eventually (oe.eventually_mem m)] with z hz hr
      change invFunOn g E (f z) = _
      rw [hz]
      exact jg.leftInvOn_invFunOn hr
    have dh := dr.complexToReal_fderiv.congr_of_eventuallyEq e
    refine ⟨dh.differentiableAt,?_⟩
    rw [dh.fderiv,det_eq_jac]
    rcases sq_eq_one_iff.mp ha with rfl|rfl <;> simp [Surface.Weyl.jac]
  have e := lintegral_abs_det_fderiv_eq_addHaar_image volume ma
    (fun x hx => (d x hx).1.hasFDerivAt.hasFDerivWithinAt) jt
  rw [im] at e
  rw [← e]
  calc
    _ = ∫⁻ _ : ℂ in A, (1 : ℝ≥0∞) := by simp
    _ = _ := by
      apply setLIntegral_congr_fun ma
      intro x hx
      simp [(d x hx).2]

namespace StretchAtlas
variable {K : ℝ} {h : X ≃ₜ Z} {pos : 0 < K} (C : StretchAtlas q h pos)
  [MeasurableSpace X] [BorelSpace X]

/-- The assembled source measure is Lebesgue area in every natural
parameter, independently of the countable atlas and its ordering. -/
theorem source_natural {D A : Set ℂ} {f : ℂ → X} (od : IsOpen D)
    (nf : NaturalDevelopment q D f) (jf : InjOn f D) (sa : A ⊆ D)
    (ma : MeasurableSet A) : C.sourceArea (f '' A) = volume A := by
  have m := ma.image_of_continuousOn_injOn (nf.hol.continuousOn.mono sa) (jf.mono sa)
  let U (i : ℕ) := A ∩ f ⁻¹' (C.f i '' C.D i)
  have mu (i : ℕ) : MeasurableSet (U i) := by
    have t := (nf.hol.continuousOn.isOpen_inter_preimage od (C.openImage i)).measurableSet
    simpa only [← inter_assoc,inter_eq_self_of_subset_left sa] using ma.inter t
  have cov : (⋃ i, disjointed U i) = A := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    have r : f x ∈ ⋃ i, C.f i '' C.D i := by
      rw [C.cover]
      exact nf.avoids_singularSet (sa hx)
    obtain ⟨i,hi⟩ := mem_iUnion.mp r
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  rw [C.source_apply m,← show volume (⋃ i, disjointed U i) = volume A from congrArg volume cov,
    measure_iUnion (disjoint_disjointed U) (MeasurableSet.disjointed mu)]
  apply tsum_congr
  intro i
  symm
  refine natural_area_agrees od (C.op i) nf (C.nat i) jf (C.inj i)
    ((disjointed_subset U i).trans (inter_subset_left.trans sa))
    (inter_subset_right.trans (C.piece_sub i)) (MeasurableSet.disjointed mu i) ?_
  rw [image_preimage_inter, C.piece_image,disjointed_apply,disjointed_apply,
    Finset.sup_eq_iSup,Finset.sup_eq_iSup]
  simp only [Finset.mem_Iio,iSup_eq_iUnion,U]
  ext x
  constructor
  · rintro ⟨w,⟨⟨hw,hf⟩,out⟩,rfl⟩
    refine ⟨⟨w,hw,rfl⟩,hf,?_⟩
    intro earlier
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp earlier
    exact out (mem_iUnion₂.mpr ⟨j,hj,hw,h⟩)
  · rintro ⟨⟨w,hw,rfl⟩,hf,out⟩
    refine ⟨w,⟨⟨hw,hf⟩,?_⟩,rfl⟩
    intro earlier
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp earlier
    exact out (mem_iUnion₂.mpr ⟨j,hj,h.2⟩)

omit [IsManifold 𝓘(ℂ) ω X] in
theorem source_singular_null (fin : (singularSet q).Finite) :
    C.sourceArea (singularSet q) = 0 := by
  rw [C.source_apply fin.measurableSet]
  apply tsum_eq_zero_iff.mpr
  intro i
  have e : C.f i ⁻¹' singularSet q ∩ C.piece i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun z hz => (C.nat i).avoids_singularSet (C.piece_sub i hz.2) hz.1
  rw [e,measure_empty]

variable [MeasurableSpace Z] [BorelSpace Z]

/-- Area in any transported univalent parameter, on an arbitrary
measurable subset of its domain. -/
theorem target_natural {D B : Set ℂ} {f : ℂ → X} (od : IsOpen D)
    (nf : NaturalDevelopment q D f) (jf : InjOn f D)
    (sb : B ⊆ stretchHomeo pos '' D) (mb : MeasurableSet B) :
    C.targetArea (transported pos h f '' B) = volume B := by
  let s := stretchHomeo pos
  let A := s ⁻¹' B
  have ma : MeasurableSet A := mb.preimage s.continuous.measurable
  have sa : A ⊆ D := by
    intro x hx
    obtain ⟨y,hy,e⟩ := sb hx
    exact s.injective e ▸ hy
  have e : s '' A = B := image_preimage_eq _ s.surjective
  rw [← e,transported_image,C.area_image
    (ma.image_of_continuousOn_injOn (nf.hol.continuousOn.mono sa) (jf.mono sa)),
    C.source_natural od nf jf sa ma,stretch_area]

omit [IsManifold 𝓘(ℂ) ω X] in
theorem target_singular_null (fin : (singularSet q).Finite) :
    C.targetArea (h '' singularSet q) = 0 := by
  rw [C.area_image fin.measurableSet,C.source_singular_null fin,mul_zero]

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem area_real {A : Set X} (m : MeasurableSet A) :
    C.targetArea.real (h '' A) = 1/K * C.sourceArea.real A := by
  rw [measureReal_def,C.area_image m,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (one_div_pos.mpr pos).le]
  rfl

end StretchAtlas
end Teichmuller.Hubbard
