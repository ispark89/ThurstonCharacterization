/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.LongSection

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

namespace LongSide
variable {A : Transversal (opposite q)} (s : LongSide A J H L)
include s
theorem dom (y : ℝ) (hy : y ∈ Icc 0 H) : xy 0 y ∈ D A :=
  (initial_germ A (s.bound _ hy)).1

theorem closed : IsClosed J := by
  have ct : Continuous (xy 0) := by unfold xy; fun_prop
  rw [s.image]
  exact (isCompact_Icc.image_of_continuousOn
    ((horizontalDevelopment_natural A).hol.continuousOn.comp ct.continuousOn s.dom)).isClosed

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem start (y : ℝ) (hy : y ∈ Ioo 0 H) : F A (xy 0 y) ∈ J :=
  s.image.symm ▸ (show F A (xy 0 y) ∈ seamSet A H from ⟨y,Ioo_subset_Icc_self hy,rfl⟩)

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem ends (p : X) (hp : p ∈ J) (miss : p ∉ ({F A (xy 0 0), F A (xy 0 H)} : Set X)) :
    ∃ y ∈ Ioo 0 H, F A (xy 0 y) = p := by
  rw [s.image] at hp
  obtain ⟨y,hy,rfl⟩ := hp
  exact ⟨y,⟨hy.1.lt_of_ne (by rintro rfl; exact miss (by simp)),
    hy.2.lt_of_ne (by rintro rfl; exact miss (by simp))⟩,rfl⟩

theorem within_sweep (sat : HorizontalSaturated q Y) (jy : J ⊆ Y) :
    swept (D A) (F A) J H ⊆ Y := by
  rintro _ ⟨y,hy,t,tp,seg,_,rfl⟩
  exact sat_run sat (horizontalDomain_open A) (horizontalDevelopment_natural A)
    tp.le seg (jy (s.start y hy))

end LongSide

def GoodBox (R : ReturnBox q J) (L : ℝ) : Prop :=
  L < R.T ∧ (∀ y ∈ Icc 0 R.H, xy 0 y ∈ R.D) ∧
    InjOn (fun y => R.f (xy 0 y)) R.base

variable [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  (C : StretchAtlas q h pos) [IsFiniteMeasure C.sourceArea]

include C in
theorem LongSide.boxes {A : Transversal (opposite q)}
    (s : LongSide A J H L) (a : q.area univ = 1) (hp : 0 < H) :
    ∃ (ι : Type) (_ : Finite ι) (R : ι → ReturnBox q J),
      (∀ i, GoodBox (R i) L) ∧
      (∀ i, (R i).region ⊆ swept (D A) (F A) J H) ∧
      closure (swept (D A) (F A) J H) = closure (⋃ i, (R i).region) := by
  obtain ⟨B,fb,l,r,sub,t⟩ := finite_return_intervals C a A hp
    (fun _ m => s.bound _ (Ioo_subset_Icc_self m)) s.closed s.start
    (s.inj.mono Ioo_subset_Icc_self) s.tr ((finite_singleton _).insert _) s.ends
  have o := horizontalDomain_open A
  have n := horizontalDevelopment_natural A
  let := CutGap.finite fb
  refine ⟨CutGap B,inferInstance,gapBox o n t,?_,gap_region_subset sub o n t,Subset.antisymm ?_ ?_⟩
  · intro i
    have inc (u : ℝ) (hu : u ∈ Ioo 0 (i.right-i.left)) : u+i.left ∈ Ioo 0 H :=
      ⟨by linarith [hu.1,(sub i.left_mem).1],by linarith [hu.2,(sub i.right_mem).2]⟩
    have eq (u : ℝ) : xy 0 u+(i.left:ℂ)*I = xy 0 (u+i.left) := by simp [xy]; ring
    refine ⟨?_,?_,?_⟩
    · change L < (t i).choose
      obtain ⟨u,hu⟩ := exists_between i.lt
      have hh : u ∈ Ioo 0 H :=
        ⟨(sub i.left_mem).1.trans_lt hu.1,hu.2.trans_le (sub i.right_mem).2⟩
      by_contra! le
      exact s.gap u hh _ ⟨(t i).choose_spec.1,le⟩ ((t i).choose_spec.2 u hu).2.2.2.1
    · intro y hy
      change y ∈ Icc 0 (i.right-i.left) at hy
      change xy 0 y+(i.left:ℂ)*I ∈ D A
      rw [eq]
      exact s.dom _ ⟨by linarith [hy.1,(sub i.left_mem).1],by linarith [hy.2,(sub i.right_mem).2]⟩
    · intro u hu v hv e
      change F A (xy 0 u+(i.left:ℂ)*I) = F A (xy 0 v+(i.left:ℂ)*I) at e
      rw [eq,eq] at e
      exact add_right_cancel (s.inj (Ioo_subset_Icc_self (inc _ hu)) (Ioo_subset_Icc_self (inc _ hv)) e)
  · rw [closure_iUnion_of_finite]
    exact swept_closure fb l r sub o n t s.closed (fun y hy => (s.tr y hy).mono fun _ e => e.mp)
  · exact closure_mono (iUnion_subset (gap_region_subset sub o n t))

include C in
theorem long_cover (a : q.area univ = 1) (lp : 0 < L) {x : X}
    (component : Y = connectedComponentIn (cutSet q)ᶜ x) (yn : Y.Nonempty)
    (np : ∀ p ∈ Y, p ∉ singularSet q → ¬ IsCompact (horizontalLeaf q p)) :
    ∃ (J : Set X) (ι : Type) (_ : Finite ι) (R : ι → ReturnBox q J),
      (∀ i, GoodBox (R i) L) ∧ (∀ i, (R i).region ⊆ Y) ∧ closure Y = closure (⋃ i, (R i).region) := by
  have nz := coefficient_nonzero_of_area a
  obtain ⟨yo,sat,_⟩ := cut_frontier nz x
  rw [← component] at yo sat
  obtain ⟨A,B,H,J,hp,jy,sa,sb,eq⟩ := long_pair a yo yn lp np
  obtain ⟨I,fi,R,gr,sr,er⟩ := sa.boxes C a hp
  obtain ⟨K,fk,S,gs,ss,es⟩ := sb.boxes C a hp
  let W := bilateral (D A) (D B) (F A) (F B) J H
  let G : I ⊕ K → ReturnBox q J := Sum.elim R S
  have e : closure W = closure (⋃ i, (G i).region) := by
    have un : (⋃ i, (G i).region) = (⋃ i, (R i).region) ∪ ⋃ i, (S i).region := by
      ext p; simp [Sum.exists,G]
    rw [un,closure_union,← er,← es,← closure_union]; rfl
  have cov : BoxCover q J W := ⟨_,inferInstance,G,e⟩
  have seam (u : ℝ) (hu : u ∈ Ioo 0 H) : F A (xy 0 u) ∈ interior (closure W) := by
    have hv : H-u ∈ Ioo 0 H := ⟨by linarith [hu.2],by linarith [hu.1]⟩
    exact seam_interior (horizontalDomain_open A) (horizontalDevelopment_natural A)
      (horizontalDomain_open B) hu (fun _ h => sa.dom _ (Ioo_subset_Icc_self h))
      (fun _ h => (sa.tr _ h).mono fun _ m => m.mp)
      (sb.dom _ (Ioo_subset_Icc_self hv)) ((sb.tr _ hv).mono fun _ m => m.mp)
      (eq _ (Ioo_subset_Icc_self hu))
  have fin : (J \ interior (closure W)).Finite := by
    apply ((finite_singleton (F A (xy 0 H))).insert (F A (xy 0 0))).subset
    rintro p ⟨pj,miss⟩
    by_contra out
    obtain ⟨u,hu,rfl⟩ := sa.ends _ pj out
    exact miss (seam _ hu)
  obtain ⟨u,hu⟩ := exists_between hp
  have fill := cov.fill_component nz sa.closed fin component
    ⟨_,jy (sa.start u hu),interior_subset (seam u hu)⟩ np
  refine ⟨J,_,inferInstance,G,?_,?_,(subset_antisymm fill (closure_mono
    (union_subset (sa.within_sweep sat jy) (sb.within_sweep sat jy)))).trans e⟩
  · rintro (i|i)
    · exact gr i
    · exact gs i
  · rintro (i|i)
    · exact (sr i).trans (sa.within_sweep sat jy)
    · exact (ss i).trans (sb.within_sweep sat jy)
end Teichmuller.Hubbard
