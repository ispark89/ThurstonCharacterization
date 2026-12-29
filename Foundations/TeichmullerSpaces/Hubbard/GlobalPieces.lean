/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.SaddleGraph

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {T : ℝ} {p : X} {D : Set ℂ} {f : ℂ → X}
  [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]

def LongImage (q : QuadraticDifferential P) (L : ℝ) (U : Set X) : Prop :=
  ∃ (b d : ℝ) (f : ℂ → X), L < b ∧ 0 < d ∧ NaturalDevelopment q (flowBox b d) f ∧
    InjOn f (flowBox b d) ∧ U = f '' flowBox b d

theorem global_pieces [MeasurableSpace X] [BorelSpace X]
    (C : StretchAtlas q h pos) [IsFiniteMeasure C.sourceArea]
    (a : q.area univ = 1) {L : ℝ} (lp : 0 < L) :
    ∃ G : Set (Set X), G.Finite ∧ G.PairwiseDisjoint id ∧ closure (⋃ U ∈ G, U) = univ ∧
      ∀ U ∈ G, IsOpen U ∧ ((U ∈ piecesOf q ∧ PeriodicRegion q U) ∨ LongImage q L U) := by
  classical
  obtain ⟨fin,dis,cov,hp⟩ := finite_piece_cover C a lp
  have split (Y : Set X) (hy : Y ∈ piecesOf q) :
      ∃ B : Set (Set X), B.Finite ∧ B.PairwiseDisjoint id ∧
        closure Y ⊆ ⋃ U ∈ B, closure U ∧
        ∀ U ∈ B, U ⊆ Y ∧ IsOpen U ∧
          ((U ∈ piecesOf q ∧ PeriodicRegion q U) ∨ LongImage q L U) := by
    obtain ⟨op,_,_,_,caseY⟩ := hp Y hy
    rcases caseY with per|⟨J,A,fa,da,rect,e⟩
    · refine ⟨{Y},finite_singleton _,?_,by simp,?_⟩
      · intro U hu V hv ne
        exact (ne ((mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hv).symm)).elim
      rintro U rfl'
      rw [mem_singleton_iff] at rfl'; subst U
      exact ⟨Subset.rfl,op,Or.inl ⟨hy,per⟩⟩
    refine ⟨ReturnBox.region '' A,fa.image _,?_,?_,?_⟩
    · rintro _ ⟨R,hr,rfl⟩ _ ⟨S,hs,rfl⟩ ne
      exact da hr hs (fun eq => ne (congrArg ReturnBox.region eq))
    · rw [e]
      exact iUnion₂_subset fun R hr => subset_iUnion₂_of_subset R.region ⟨R,hr,rfl⟩ Subset.rfl
    rintro _ ⟨R,hr,rfl⟩
    obtain ⟨sub,len,inj⟩ := rect R hr
    exact ⟨sub,R.open_region,Or.inr ⟨R.T,R.H,R.f,len,R.height,R.nat.mono R.domain_sub,inj,rfl⟩⟩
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

theorem all_long_rectangles [MeasurableSpace X] [BorelSpace X]
    (C : StretchAtlas q h pos) [IsFiniteMeasure C.sourceArea]
    (a : q.area univ = 1) {L : ℝ} (lp : 0 < L)
    (np : ∀ x ∉ singularSet q, ¬ IsCompact (horizontalLeaf q x)) :
    ∃ G : Set (Set X), G.Finite ∧ G.PairwiseDisjoint id ∧ closure (⋃ U ∈ G, U) = univ ∧
      ∀ U ∈ G, IsOpen U ∧ LongImage q L U := by
  obtain ⟨G,fin,d,cov,data⟩ := global_pieces C a lp
  refine ⟨G,fin,d,cov,?_⟩
  intro U hu
  obtain ⟨op,h⟩ := data U hu
  refine ⟨op,h.resolve_left ?_⟩
  rintro ⟨⟨x,hx,rfl⟩,T,_,all⟩
  obtain ⟨reg,_,kc,_⟩ := all x (mem_connectedComponentIn hx)
  exact np x reg kc
end Teichmuller.Hubbard
