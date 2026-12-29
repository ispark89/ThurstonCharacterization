/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.BoxCuts

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {Y : Set X} {L H : ℝ}
local notation "D" => horizontalDomain
local notation "F" => horizontalDevelopment

namespace ReturnBox
variable (R : ReturnBox q J) {B : Set ℝ} (sub : B ⊆ Icc 0 R.H)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem cut_base (i : CutGap B) (h : B ⊆ Icc 0 R.H) : i.interval ⊆ R.base := by
  rw [R.interval]
  exact fun _ m => ⟨(h i.left_mem).1.trans_lt m.1,m.2.trans_le (h i.right_mem).2⟩

def slice (i : CutGap B) (h : B ⊆ Icc 0 R.H) : ReturnBox q J :=
  returnBox_of_interval i.lt R.length R.op R.nat (fun y hy =>
    let m := R.cut_base i h hy
    ⟨R.length,R.domain y m,R.start y m,R.back y m,R.free y m⟩)

include sub
omit [T2Space X] in
theorem slice_region (i : CutGap B) :
    (R.slice i sub).region = R.f '' transverseRect 0 R.T i.left i.right := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z.re ∈ Ioo 0 R.T ∧ z.im ∈ Ioo 0 (i.right-i.left) at hz
    refine ⟨z+(i.left:ℂ)*I,?_,rfl⟩
    simp [transverseRect]
    exact ⟨hz.1.1,hz.1.2,hz.2.1,by linarith [hz.2.2]⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z-(i.left:ℂ)*I,?_,?_⟩
    · change (z-_).re ∈ Ioo 0 R.T ∧ (z-_).im ∈ Ioo 0 (i.right-i.left)
      simp
      exact ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩
    · change R.f (z-(i.left:ℂ)*I+(i.left:ℂ)*I) = R.f z
      rw [sub_add_cancel]

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem slice_inside (i : CutGap B) :
    transverseRect 0 R.T i.left i.right ⊆ flowBox R.T R.H := by
  intro z hz
  have m := R.cut_base i sub (show z.im ∈ i.interval from hz.2.2)
  rw [R.interval] at m
  exact ⟨⟨hz.1,hz.2.1⟩,m⟩

omit [T2Space X] in
theorem slice_good (good : GoodBox R L) (i : CutGap B) : GoodBox (R.slice i sub) L := by
  have eq (u : ℝ) : xy 0 u+(i.left:ℂ)*I = xy 0 (u+i.left) := by simp [xy]; ring
  refine ⟨good.1,?_,?_⟩
  · intro y hy
    change y ∈ Icc 0 (i.right-i.left) at hy
    change xy 0 y+(i.left:ℂ)*I ∈ R.D
    rw [eq]
    exact good.2.1 _ ⟨by linarith [hy.1,(sub i.left_mem).1],by linarith [hy.2,(sub i.right_mem).2]⟩
  · intro u hu v hv e
    have mem (w : ℝ) (hw : w ∈ (R.slice i sub).base) : w+i.left ∈ R.base := by
      change w ∈ Ioo 0 (i.right-i.left) at hw
      exact R.cut_base i sub ⟨by linarith [hw.1],by linarith [hw.2]⟩
    change R.f (xy 0 u+(i.left:ℂ)*I) = R.f (xy 0 v+(i.left:ℂ)*I) at e
    rw [eq,eq] at e
    exact add_right_cancel (good.2.2 (mem u hu) (mem v hv) e)

theorem slice_separate (good : GoodBox R L) {i j : CutGap B} (ne : i ≠ j) :
    Disjoint (R.slice i sub).region (R.slice j sub).region := by
  rw [R.slice_region sub,R.slice_region sub]
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
  have h := R.embedded good (R.slice_inside sub j hw) (R.slice_inside sub i hz) e
  subst w
  exact disjoint_left.mp (CutGap.pairwise ne) hz.2.2 hw.2.2

omit [T2Space X] in
theorem dense_slices (fb : B.Finite) (lo : 0 ∈ B) (hi : R.H ∈ B) :
    R.region ⊆ closure (⋃ i : CutGap B, (R.slice i sub).region) := by
  rintro _ ⟨z,hz,rfl⟩
  apply mem_closure_iff_nhds.mpr
  intro U hu
  have ct : Continuous (xy z.re) := by unfold xy; fun_prop
  have cf := R.nat.hol.continuousOn.continuousAt (R.op.mem_nhds (R.domain_sub hz))
  have td : Tendsto (xy z.re) (𝓝 z.im) (𝓝 z) := by simpa [xy,re_add_im] using (ct.continuousAt (x := z.im)).tendsto
  have v : ∀ᶠ t in 𝓝 z.im, t ∈ Ioo 0 R.H ∧ R.f (xy z.re t) ∈ U :=
    (isOpen_Ioo.eventually_mem hz.2).and ((cf.tendsto.comp td) hu)
  obtain ⟨u,⟨ub,uu⟩,un⟩ := ((infinite_of_mem_nhds z.im v).sdiff fb).nonempty
  obtain ⟨i,ui⟩ := mem_iUnion.mp (show u ∈ ⋃ i : CutGap B, i.interval by
    rw [CutGap.cover fb lo hi sub]; exact ⟨ub,un⟩)
  refine ⟨_,uu,mem_iUnion.mpr ⟨i,?_⟩⟩
  rw [R.slice_region sub]
  exact mem_image_of_mem _ (show xy z.re u ∈ transverseRect 0 R.T i.left i.right by
    simpa [transverseRect,xy,CutGap.interval] using And.intro hz.1.1 (And.intro hz.1.2 ui))

omit [T2Space X] in
theorem slice_decision (i : CutGap B) (S : ReturnBox q J) (cuts : R.cuts S ⊆ B) :
    (R.slice i sub).region ⊆ S.region ∨ Disjoint (R.slice i sub).region S.region := by
  rw [R.slice_region sub]
  let V := transverseRect 0 R.T i.left i.right
  have conn := (transverseRect_convex 0 R.T i.left i.right).isPreconnected.image R.f
    (R.nat.hol.continuousOn.mono ((R.slice_inside sub i).trans R.domain_sub))
  by_cases hit : (R.f '' V ∩ S.region).Nonempty
  · left
    apply conn.subset_of_closure_inter_subset S.open_region hit
    rintro _ ⟨hc,z,hz,rfl⟩
    by_contra miss
    apply disjoint_left.mp i.disjoint_cuts hz.2.2
    refine cuts ⟨(R.slice_inside sub i hz).2,z.re,⟨hz.1,hz.2.1⟩,?_⟩
    rw [show xy z.re z.im = z from re_add_im z]
    exact ⟨hc,fun h => miss (interior_subset h)⟩
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hit))
end ReturnBox

def regions (S : Set (ReturnBox q J)) := ⋃ R ∈ S, R.region

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem region_sub {A : Set (ReturnBox q J)} {U : ReturnBox q J} (h : U ∈ A) : U.region ⊆ regions A :=
  fun _ m => mem_iUnion₂.mpr ⟨U,h,m⟩

theorem disjointize {S : Set (ReturnBox q J)} (fs : S.Finite) (good : ∀ R ∈ S, GoodBox R L) :
    ∃ A : Set (ReturnBox q J), A.Finite ∧ A.PairwiseDisjoint ReturnBox.region ∧
      (∀ R ∈ A, GoodBox R L) ∧ regions A ⊆ regions S ∧ regions S ⊆ closure (regions A) := by
  induction S,fs using Set.Finite.induction_on with
  | empty => exact ⟨∅,finite_empty,by simp,good,Subset.rfl,subset_closure⟩
  | @insert R S _ _ ih =>
    obtain ⟨A,fa,pa,ga,into,dense⟩ := ih (fun _ h => good _ (Or.inr h))
    have g := good R (mem_insert _ _)
    let B := insert 0 (insert R.H (⋃ U ∈ A, R.cuts U))
    have fb : B.Finite := ((fa.biUnion fun U _ => R.finite_cuts U g).insert _).insert _
    have sub : B ⊆ Icc 0 R.H := by
      rintro y (rfl|rfl|h)
      · exact ⟨le_rfl,R.height.le⟩
      · exact ⟨R.height.le,le_rfl⟩
      obtain ⟨U,_,hu⟩ := mem_iUnion₂.mp h
      exact Ioo_subset_Icc_self hu.1
    let := CutGap.finite fb
    let keep := {i : CutGap B | ∀ U ∈ A, Disjoint (R.slice i sub).region U.region}
    let M := (fun i => R.slice i sub) '' keep
    have fm : M.Finite := (Set.toFinite keep).image _
    have pm : M.PairwiseDisjoint ReturnBox.region := by
      rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ ne
      exact R.slice_separate sub g (fun e => ne (congrArg (fun k => R.slice k sub) e))
    have sep : (M ∪ A).PairwiseDisjoint ReturnBox.region := by
      apply pm.union pa
      rintro _ ⟨i,hi,rfl⟩ U hu _
      exact hi U hu
    have old : regions A ⊆ regions (M ∪ A) :=
      iUnion₂_mono' fun U h => ⟨U,Or.inr h,Subset.rfl⟩
    have split : regions (insert R S) = R.region ∪ regions S := by simp [regions]
    refine ⟨M ∪ A,fm.union fa,sep,?_,?_,?_⟩
    · rintro U (⟨i,_,rfl⟩|h)
      · exact R.slice_good sub g i
      exact ga U h
    · rw [split]
      apply iUnion₂_subset
      rintro U (⟨i,_,rfl⟩|h)
      · rw [R.slice_region sub]
        exact (image_mono (R.slice_inside sub i)).trans subset_union_left
      exact ((show U.region ⊆ regions A from region_sub h).trans into).trans subset_union_right
    · rw [split]
      refine union_subset ((R.dense_slices sub fb (by simp [B]) (by simp [B])).trans
        (closure_mono (iUnion_subset ?_))) (dense.trans (closure_mono old))
      intro i
      by_cases k : i ∈ keep
      · exact region_sub (show R.slice i sub ∈ M ∪ A from Or.inl ⟨i,k,rfl⟩)
      change ¬ ∀ U ∈ A, Disjoint (R.slice i sub).region U.region at k
      push Not at k
      obtain ⟨U,hU,bad⟩ := k
      have cuts : R.cuts U ⊆ B := fun y hy => Or.inr (Or.inr (mem_iUnion₂.mpr ⟨U,hU,hy⟩))
      exact ((R.slice_decision sub i U cuts).resolve_right bad).trans
        ((show U.region ⊆ regions A from region_sub hU).trans old)

theorem long_rectangles [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    (C : StretchAtlas q h pos) [IsFiniteMeasure C.sourceArea]
    (a : q.area univ = 1) (lp : 0 < L) {x : X}
    (component : Y = connectedComponentIn (cutSet q)ᶜ x) (yn : Y.Nonempty)
    (np : ∀ p ∈ Y, p ∉ singularSet q → ¬ IsCompact (horizontalLeaf q p)) :
    ∃ (J : Set X) (A : Set (ReturnBox q J)), A.Finite ∧ A.PairwiseDisjoint ReturnBox.region ∧
      (∀ R ∈ A, R.region ⊆ Y ∧ L < R.T ∧ InjOn R.f (flowBox R.T R.H)) ∧
      closure Y = ⋃ R ∈ A, closure R.region := by
  obtain ⟨J,ι,fi,R,g,s,e⟩ := long_cover C a lp component yn np
  obtain ⟨A,fa,pa,ga,into,dense⟩ := disjointize (finite_range R)
    (L := L) (by rintro _ ⟨i,rfl⟩; exact g i)
  refine ⟨J,A,fa,pa,fun r hr => ⟨?_,(ga r hr).1,r.embedded (ga r hr)⟩,?_⟩
  · intro p hp
    obtain ⟨_,⟨i,rfl⟩,m⟩ := mem_iUnion₂.mp (into (region_sub hr hp))
    exact s i m
  have im : regions (range R) = ⋃ i, (R i).region := by simp [regions]
  rw [e,← im,show closure (regions (range R)) = closure (regions A) from
    subset_antisymm (closure_minimal dense isClosed_closure) (closure_mono into)]
  exact subset_antisymm (closure_minimal (iUnion₂_mono fun _ _ => subset_closure)
    (fa.isClosed_biUnion fun _ _ => isClosed_closure))
    (iUnion₂_subset fun U hu => closure_mono (region_sub hu))

end Teichmuller.Hubbard
