/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.SourceArea
public import Foundations.TeichmullerSpaces.Hubbard.FlatPieces
public import Foundations.TeichmullerSpaces.Hubbard.BandSingular
public import Foundations.TeichmullerSpaces.Hubbard.FrontierNull
public import Foundations.TeichmullerSpaces.Hubbard.MeasuredBox

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X]
  (C : StretchAtlas q h pos) {L : ℝ}

include C in
/-- When a singularity exists there is no transverse lattice identification.
The full periodic component itself is the image of one cylinder. -/
theorem periodic_cylinder_eq [IsFiniteMeasure C.sourceArea] {Y : Set X}
    (yo : IsOpen Y) (conn : IsConnected Y) (sat : HorizontalSaturated q Y)
    (per : PeriodicRegion q Y) (sing : (singularSet q).Nonempty) : CylinderImage q Y := by
  obtain ⟨H,f,o,cv,z,nf,eq,T,tp,hit⟩ := full_band yo conn sat per
  obtain ⟨c,cp,pr,j⟩ := band_periods_singular H o cv z nf T tp hit sing
  obtain ⟨A,n,e⟩ := bounded_cylinder C o cv ⟨0,z⟩ nf cp pr j
  exact ⟨A,n,(e.trans eq).symm⟩

variable [CompactSpace X] [SecondCountableTopology X]

/-- All charts in the decomposition come from natural coordinates on a
neighborhood of each closed horizontal segment, including both ends. -/
def FromBox (B : StripChart C.sourceArea) : Prop :=
  ∃ (J : Set X) (R : ReturnBox q J) (j : InjOn R.f (flowBox R.T R.H)),
    B = R.toStrip C j

theorem measured_pieces (a : q.area univ = 1) (lp : 0 < L) :
    ∃ D : LongDecomposition C.sourceArea L, ∀ i, FromBox C (D.chart i) := by
  classical
  let : IsFiniteMeasure C.sourceArea := C.source_finite
  obtain ⟨G,fg,dg,cg,pg⟩ := flat_pieces C a lp
  let : Fintype G := fg.fintype
  choose S R inj sub dense len using fun i : G => (pg i.val i.property).cut
  let B := fun i => (R i).toStrip C (inj i)
  have cov : (⋃ i, (R i).region) =ᵐ[C.sourceArea] univ := by
    have bd : ∀ᵐ x ∂C.sourceArea, ∀ i, x ∉ frontier (R i).region :=
      ae_all_iff.mpr fun i => ae_iff.mpr (by simpa using ReturnBox.frontier_null C a (R i))
    have d : closure (⋃ i : G, (R i).region) = univ := by
      apply eq_univ_of_univ_subset
      rw [← cg]
      apply closure_minimal _ isClosed_closure
      exact iUnion₂_subset fun U hu =>
        (dense ⟨U,hu⟩).trans (closure_mono (subset_iUnion (fun i : G => (R i).region) (⟨U,hu⟩ : G)))
    rw [closure_iUnion_of_finite] at d
    filter_upwards [bd] with x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (d.symm ▸ (mem_univ x) :
      x ∈ ⋃ i : G, closure (R i).region)
    have m : x ∈ interior (R i).region := by
      by_contra bad
      exact hx i ⟨hi,bad⟩
    constructor
    · exact fun _ => trivial
    · exact fun _ => mem_iUnion.mpr ⟨i,interior_subset m⟩
  have sep : Pairwise fun i j => AEDisjoint C.sourceArea (B i).piece (B j).piece := by
    intro i j ne
    have d : Disjoint i.val j.val := dg i.property j.property (fun e => ne (Subtype.ext e))
    exact (d.mono (sub i) (sub j)).aedisjoint
  let D : LongDecomposition C.sourceArea L := {
    ι := G
    chart := B
    measurable := fun i => (R i).open_region.measurableSet.nullMeasurableSet
    disjoint := sep
    cover := cov
    long := fun i nc => (len i nc).le }
  exact ⟨D,fun i => ⟨S i,R i,inj i,rfl⟩⟩

theorem long_rectangles_of_boxes (a : q.area univ = 1) {H : X → ℝ} {δ : ℝ}
    (lines : ∀ (J : Set X) (R : ReturnBox q J) (j : InjOn R.f (flowBox R.T R.H)),
      (R.toStrip C j).LineBound H δ) : LongRectangles C.sourceArea H δ := by
  intro L lp
  obtain ⟨D,box⟩ := measured_pieces C a lp
  refine ⟨D,?_⟩
  intro i
  obtain ⟨J,R,j,e⟩ := box i
  rw [e]
  exact lines J R j
end Teichmuller.Hubbard
