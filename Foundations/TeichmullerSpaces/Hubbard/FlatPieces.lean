/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.FullBand
public import Foundations.TeichmullerSpaces.Hubbard.BandCell
public import Foundations.TeichmullerSpaces.Hubbard.BoundedBands
public import Foundations.TeichmullerSpaces.Hubbard.CylinderBox

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {L : ℝ} {Y : Set X}

/-- A full embedded cylinder, with a natural coordinate on its universal cover. -/
def CylinderImage (q : QuadraticDifferential P) (U : Set X) : Prop :=
  ∃ A : Surface.FiniteType.Cylinder P, NaturalDevelopment q (strip A.h) A.g ∧ U = A.region

/-- Retain the continuation across the two vertical sides for later estimates. -/
def FlatPiece (q : QuadraticDifferential P) (L : ℝ) (U : Set X) : Prop :=
  CylinderImage q U ∨ ∃ (J : Set X) (R : ReturnBox q J),
    L < R.T ∧ InjOn R.f (flowBox R.T R.H) ∧ U = R.region

omit [T2Space X] in
theorem FlatPiece.geometry {U : Set X} (m : FlatPiece q L U) :
    IsOpen U ∧ (CylinderImage q U ∨ LongImage q L U) := by
  rcases m with ⟨A,n,rfl⟩|⟨J,R,l,j,rfl⟩
  · have o : IsOpen (strip A.h) := isOpen_lt continuous_im.abs continuous_const
    exact ⟨band_image_open o n,Or.inl ⟨A,n,rfl⟩⟩
  exact ⟨R.open_region,Or.inr ⟨R.T,R.H,R.f,l,R.height,R.nat.mono R.domain_sub,j,rfl⟩⟩

omit [T2Space X] in
theorem FlatPiece.cut {U : Set X} (m : FlatPiece q L U) :
    ∃ (J : Set X) (R : ReturnBox q J), InjOn R.f (flowBox R.T R.H) ∧
      R.region ⊆ U ∧ U ⊆ closure R.region ∧ (R.cylinder = false → L < R.T) := by
  rcases m with ⟨A,n,rfl⟩|⟨J,R,l,j,rfl⟩
  · obtain ⟨J,R,cyl,inj,sub,dense⟩ := cylinder_box A n
    exact ⟨J,R,inj,sub,dense,by simp [cyl]⟩
  exact ⟨J,R,j,Subset.rfl,subset_closure,fun _ => l⟩

variable [MeasurableSpace X] [BorelSpace X] (C : StretchAtlas q h pos)
  [IsFiniteMeasure C.sourceArea]

include C in
theorem periodic_cylinder (yo : IsOpen Y) (conn : IsConnected Y)
    (sat : HorizontalSaturated q Y) (per : PeriodicRegion q Y) :
    ∃ U ⊆ Y, CylinderImage q U ∧ Y ⊆ closure U := by
  obtain ⟨H,f,o,cv,z,nf,eq,T,tp,hit⟩ := full_band yo conn sat per
  obtain ⟨c,cp,pr,B,bo,bc,bn,bh,inj,dense⟩ := band_periods H o cv z nf T tp hit
  obtain ⟨A,n,ea⟩ := bounded_cylinder C bo bc bn (nf.mono (preimage_mono bh)) cp
    (fun w hw => pr w (bh hw)) inj
  rw [← eq]
  exact ⟨_,image_mono (preimage_mono bh),⟨A,n,ea.symm⟩,dense⟩

variable [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]

include C in
theorem flat_pieces (a : q.area univ = 1) (lp : 0 < L) :
    ∃ G : Set (Set X), G.Finite ∧ G.PairwiseDisjoint id ∧ closure (⋃ U ∈ G, U) = univ ∧
      ∀ U ∈ G, FlatPiece q L U := by
  classical
  obtain ⟨fin,dis,cov,hp⟩ := finite_piece_cover C a lp
  have split (Y : Set X) (hy : Y ∈ piecesOf q) :
      ∃ B : Set (Set X), B.Finite ∧ B.PairwiseDisjoint id ∧
        closure Y ⊆ ⋃ U ∈ B, closure U ∧ ∀ U ∈ B, U ⊆ Y ∧ FlatPiece q L U := by
    obtain ⟨op,conn,sat,_,caseY⟩ := hp Y hy
    rcases caseY with per|⟨J,A,fa,da,rect,e⟩
    · obtain ⟨U,uy,cu,d⟩ := periodic_cylinder C op conn sat per
      refine ⟨{U},finite_singleton _,?_,?_,?_⟩
      · intro V hv W hw ne
        exact (ne ((mem_singleton_iff.mp hv).trans (mem_singleton_iff.mp hw).symm)).elim
      · simpa using closure_minimal d isClosed_closure
      simpa using And.intro uy (show FlatPiece q L U from Or.inl cu)
    refine ⟨ReturnBox.region '' A,fa.image _,?_,?_,?_⟩
    · rintro _ ⟨R,hr,rfl⟩ _ ⟨S,hs,rfl⟩ ne
      exact da hr hs (fun eq => ne (congrArg ReturnBox.region eq))
    · rw [e]
      exact iUnion₂_subset fun R hr => subset_iUnion₂_of_subset R.region ⟨R,hr,rfl⟩ Subset.rfl
    rintro _ ⟨R,hr,rfl⟩
    obtain ⟨sub,len,inj⟩ := rect R hr
    exact ⟨sub,Or.inr ⟨J,R,len,inj,rfl⟩⟩
  choose! B fb db dense info using split
  refine ⟨⋃ Y ∈ piecesOf q, B Y,fin.biUnion fb,?_,?_,?_⟩
  · intro U hu V hv ne
    obtain ⟨Y,hy,uy⟩ := mem_iUnion₂.mp hu
    obtain ⟨W,hw,vw⟩ := mem_iUnion₂.mp hv
    by_cases eq : Y = W
    · subst W; exact db Y hy uy vw ne
    exact (dis hy hw eq).mono (info Y hy U uy).1 (info W hw V vw).1
  · apply eq_univ_of_univ_subset
    rw [← cov]
    refine iUnion₂_subset fun Y hy => (dense Y hy).trans (iUnion₂_subset ?_)
    intro U hu
    exact closure_mono (subset_iUnion₂_of_subset U (mem_iUnion₂.mpr ⟨Y,hy,hu⟩) Subset.rfl)
  intro U hu
  obtain ⟨Y,hy,hU⟩ := mem_iUnion₂.mp hu
  exact (info Y hy U hU).2

include C in
/-- Hubbard I, Proposition 5.3.4, for a unit-area differential in a stretch atlas. -/
theorem proposition_5_3_4 (a : q.area univ = 1) (lp : 0 < L) :
    ∃ G : Set (Set X), G.Finite ∧ G.PairwiseDisjoint id ∧ closure (⋃ U ∈ G, U) = univ ∧
      ∀ U ∈ G, IsOpen U ∧ (CylinderImage q U ∨ LongImage q L U) := by
  obtain ⟨G,fin,dis,cov,data⟩ := flat_pieces C a lp
  exact ⟨G,fin,dis,cov,fun U m => (data U m).geometry⟩
end Teichmuller.Hubbard
