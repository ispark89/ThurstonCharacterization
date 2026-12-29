/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.HyperbolicCells
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section
open Set Function Metric Topology Filter Surface
open scoped UpperHalfPlane Convex unitInterval Manifold ContDiff
noncomputable section
namespace Surface.Disk
local notation "KD" => Metric.ball (0:ℂ) 1

/-- A nonempty compact convex subset of a line is a closed segment.
The linear projection may be any one that is injective on the set. -/
theorem compact_convex_segment_of_projection {B : Set ℂ} (cp : IsCompact B)
    (conv : Convex ℝ B) (ne : B.Nonempty) (f : ℂ →L[ℝ] ℝ) (inj : InjOn f B) :
    ∃ x ∈ B, ∃ y ∈ B, B = segment ℝ x y := by
  obtain ⟨x,hx,hmin⟩ := cp.exists_isMinOn ne f.continuous.continuousOn
  obtain ⟨y,hy,hmax⟩ := cp.exists_isMaxOn ne f.continuous.continuousOn
  have ins := conv.segment_subset hx hy
  refine ⟨x,hx,y,hy,Subset.antisymm ?_ ins⟩
  intro z hz
  have zmem : f z ∈ segment ℝ (f x) (f y) := by
    rw [segment_eq_Icc (hmin hy)]
    exact ⟨hmin hz,hmax hz⟩
  have im : f '' segment ℝ x y = segment ℝ (f x) (f y) :=
    image_segment ℝ f.toLinearMap.toAffineMap x y
  rw [← im] at zmem
  obtain ⟨w,hw,eq⟩ := zmem
  exact inj (ins hw) hz eq ▸ hw

/-- In complex coordinates, one of the coordinate projections is
injective on every genuine affine line. -/
theorem compact_convex_segment_of_line {B : Set ℂ} (cp : IsCompact B)
    (conv : Convex ℝ B) (ne : B.Nonempty)
    {p q c : ℝ} (nonzero : p ≠ 0 ∨ q ≠ 0)
    (line : ∀ w ∈ B, p*w.re+q*w.im=c) :
    ∃ x ∈ B, ∃ y ∈ B, B = segment ℝ x y := by
  rcases nonzero with np|nq
  · apply compact_convex_segment_of_projection cp conv ne Complex.imCLM
    intro x hx y hy eq
    have ei : x.im = y.im := eq
    have l := line x hx
    have r := line y hy
    apply Complex.ext _ ei
    apply mul_left_cancel₀ np
    rw [ei] at l
    linarith
  · apply compact_convex_segment_of_projection cp conv ne Complex.reCLM
    intro x hx y hy eq
    have er : x.re = y.re := eq
    have l := line x hx
    have r := line y hy
    apply Complex.ext er
    apply mul_left_cancel₀ nq
    rw [er] at l
    linarith

def kleinConst (a : ℍ) : ℝ := (1+a.re^2+a.im^2)/a.im
def kleinRe (a : ℍ) : ℝ := -2*a.re/a.im
def kleinIm (a : ℍ) : ℝ := (1-a.re^2-a.im^2)/a.im

theorem kleinAffine_eq (a : ℍ) (w : ℂ) :
    kleinAffine a w = kleinConst a+kleinRe a*w.re+kleinIm a*w.im := by
  unfold kleinAffine kleinConst kleinRe kleinIm
  have ne := a.im_pos.ne'
  field_simp
  ring

/-- Distinct hyperbolic sites have different linear coefficients in the
bisector equation. Otherwise their distance order would be constant,
contradicting the order at the sites themselves. -/
theorem klein_bisector_nonzero {a b : ℍ} (ne : a ≠ b) :
    kleinRe a-kleinRe b ≠ 0 ∨ kleinIm a-kleinIm b ≠ 0 := by
  by_contra! h
  have er := sub_eq_zero.mp h.1
  have ei := sub_eq_zero.mp h.2
  have ab : kleinAffine a (klein a) < kleinAffine b (klein a) := by
    apply lt_of_le_of_ne ((klein_dist_le a a b).mp (by rw [dist_self]; exact dist_nonneg))
    intro eq
    have d := (klein_dist_le a b a).mpr eq.ge
    rw [dist_self] at d
    exact (dist_pos.mpr ne).not_ge d
  have ba : kleinAffine b (klein b) < kleinAffine a (klein b) := by
    apply lt_of_le_of_ne ((klein_dist_le b b a).mp (by rw [dist_self]; exact dist_nonneg))
    intro eq
    have d := (klein_dist_le b a b).mpr eq.ge
    rw [dist_self] at d
    exact (dist_pos.mpr ne.symm).not_ge d
  rw [kleinAffine_eq,kleinAffine_eq,er,ei] at ab
  rw [kleinAffine_eq,kleinAffine_eq,er,ei] at ba
  linarith

/-- A finite Voronoi boundary piece is a compact segment in Klein
coordinates, unless it is empty. Degenerate segments are allowed. -/
theorem klein_bisector_segment {L : Set ℍ} {a b : ℍ}
    (cp : IsCompact (metricVoronoi L a)) (ne : a ≠ b) :
    let B := {z ∈ metricVoronoi L a | dist z a = dist z b}
    B = ∅ ∨ ∃ x ∈ klein '' B, ∃ y ∈ klein '' B, klein '' B = segment ℝ x y := by
  dsimp only
  let B : Set ℍ := {z ∈ metricVoronoi L a | dist z a = dist z b}
  rcases B.eq_empty_or_nonempty with em|nonempty
  · exact Or.inl em
  have eq : klein '' B = klein '' metricVoronoi L a ∩
      {w | kleinAffine a w = kleinAffine b w} := by
    ext w
    constructor
    · rintro ⟨z,⟨hz,e⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,le_antisymm ((klein_dist_le z a b).mp e.le)
        ((klein_dist_le z b a).mp e.ge)⟩
    · rintro ⟨⟨z,hz,rfl⟩,e⟩
      exact ⟨z,⟨hz,le_antisymm ((klein_dist_le z a b).mpr e.le)
        ((klein_dist_le z b a).mpr e.ge)⟩,rfl⟩
  have cB : IsCompact B := cp.of_isClosed_subset
    ((metricVoronoi_closed L a).inter (isClosed_eq (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const))) (fun _ h => h.1)
  have conv : Convex ℝ (klein '' B) := by
    rw [eq]
    intro x hx y hy s t hs ht hst
    refine ⟨klein_voronoi_convex L a hx.1 hy.1 hs ht hst,?_⟩
    change kleinAffine a (s • x+t • y) = kleinAffine b (s • x+t • y)
    rw [klein_affine_mix a x y s t hst,klein_affine_mix b x y s t hst,hx.2,hy.2]
  right
  apply compact_convex_segment_of_line (cB.image klein_continuous) conv (nonempty.image _)
    (klein_bisector_nonzero ne) (c := kleinConst b-kleinConst a)
  intro w hw
  have h := (eq ▸ hw).2
  change kleinAffine a w = kleinAffine b w at h
  rw [kleinAffine_eq,kleinAffine_eq] at h
  linarith

/-- A topological edge piece is either empty, a point, or the image of
an injective path, with the endpoint parameterization retained. -/
def ArcPiece {S : Type} [TopologicalSpace S] (B : Set S) : Prop :=
  B = ∅ ∨ (∃ x, B = {x}) ∨ ∃ x y : S, ∃ p : Path x y, Injective p ∧ range p = B

theorem klein_bisector_arc {S : Type} [TopologicalSpace S] {T : ℍ → S}
    (ct : Continuous T) {L : Set ℍ} {a b : ℍ}
    (cp : IsCompact (metricVoronoi L a)) (inj : InjOn T (metricVoronoi L a)) (ne : a ≠ b) :
    ArcPiece (T '' {z ∈ metricVoronoi L a | dist z a = dist z b}) := by
  let B : Set ℍ := {z ∈ metricVoronoi L a | dist z a = dist z b}
  rcases klein_bisector_segment cp ne with em|⟨x,hx,y,hy,eq⟩
  · exact Or.inl (by rw [em,image_empty])
  change klein '' B = segment ℝ x y at eq
  have sb : segment ℝ x y ⊆ KD := by
    rw [← eq]
    rintro _ ⟨z,_,rfl⟩
    exact klein_inside z
  let U (w : KD) := T (unklein w)
  have cU : Continuous U := ct.comp unklein_continuous
  let p : C(I,KD) := ⟨fun t => ⟨Path.segment x y t,sb (by rw [← Path.range_segment]; exact mem_range_self _)⟩,
    (Path.segment x y).continuous.subtype_mk _⟩
  let F : C(I,S) := ⟨U ∘ p,cU.comp p.continuous⟩
  have rF : range F = T '' B := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      have mt : (p t).val ∈ klein '' B := by rw [eq,← Path.range_segment]; exact mem_range_self _
      obtain ⟨w,hw,ew⟩ := mt
      have e : unklein (p t) = w := by rw [← unklein_klein w]; congr 1; exact Subtype.ext ew.symm
      exact ⟨w,hw,congrArg T e.symm⟩
    · rintro ⟨w,hw,rfl⟩
      have mk : klein w ∈ range (Path.segment x y) := by rw [Path.range_segment,← eq]; exact mem_image_of_mem _ hw
      obtain ⟨t,et⟩ := mk
      have e : p t = ⟨klein w,klein_inside w⟩ := Subtype.ext et
      exact ⟨t,show T (unklein (p t)) = T w by rw [e,unklein_klein]⟩
  by_cases exy : x = y
  · right
    left
    subst y
    have const (t : I) : p t = p 0 := Subtype.ext (by simp [p,Path.segment_same])
    refine ⟨F 0,?_⟩
    rw [← rF]
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact mem_singleton_iff.mpr (congrArg U (const t))
    · intro hz
      exact ⟨0,(mem_singleton_iff.mp hz).symm⟩
  · right
    right
    refine ⟨F 0,F 1,⟨F,rfl,rfl⟩,?_,rF⟩
    intro t s e
    have mb (t : I) : unklein (p t) ∈ B := by
      have mt : (p t).val ∈ klein '' B := by rw [eq,← Path.range_segment]; exact mem_range_self _
      obtain ⟨w,hw,ew⟩ := mt
      have pw : p t = ⟨klein w,klein_inside w⟩ := Subtype.ext ew.symm
      rwa [pw,unklein_klein]
    have h : unklein (p t) = unklein (p s) := inj (mb t).1 (mb s).1 e
    have e' := kleinHomeomorph.symm.injective h
    exact Path.segment_injective_of_ne exy (congrArg Subtype.val e')

/-- The projected skeleton of a compact hyperbolic quotient consists of
finitely many actual embedded arcs (or isolated degenerate pieces).
The finite family is indexed by the finite union of finite bisector
sets for the cells. Shared endpoints and possible duplicate pieces
are retained; a regular CW incidence theorem is still separate. -/
theorem hyperbolic_marked_cell_decomposition_with_arcs {X S : Type}
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace S] [T2Space S] [CompactSpace S]
    (C : Surface.Collar.Cover X) (e : X ≃ₜ S) {P : Set S} (fin : P.Finite) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ (D i).A) ∧
      (∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A) ∧
      (∀ i (y : (D i).A), y.val ∈ P → (D i).e.symm y = diskCenter) ∧
      ∃ (κ : Type) (_ : Finite κ) (B : κ → Set S),
        (∀ j, ArcPiece (B j)) ∧ (⋃ i, frontier (D i).A) = ⋃ j, B j := by
  classical
  let T : ℍ → S := fun z => e (C.proj z.coe)
  have ct : Continuous T := ((C.covering.comp_homeomorph halfPlaneHomeomorph).homeomorph_comp e).continuous
  obtain ⟨ι,fi,D,cover,overlap,mark,edges⟩ := hyperbolic_marked_cell_decomposition C e fin
  obtain ⟨K,edges⟩ := edges
  choose a N al nf ns eq cp inj bd using edges
  let L : ι → Set _ := fun _ => T ⁻¹' K
  let := Fintype.ofFinite ι
  let (i : ι) := (nf i).fintype
  let κ := Σ i : ι, N i
  let B (j : κ) : Set S := T '' {z ∈ metricVoronoi (L j.1) (a j.1) | dist z (a j.1) = dist z j.2.val}
  refine ⟨ι,fi,D,cover,overlap,mark,κ,Finite.of_fintype κ,B,?_,?_⟩
  · intro j
    exact klein_bisector_arc ct (cp j.1) (inj j.1) (Ne.symm (ns j.1 j.2.property).2)
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [bd i] at hi
      obtain ⟨b,hb⟩ := mem_iUnion.mp hi
      obtain ⟨hn,hm⟩ := mem_iUnion.mp hb
      exact mem_iUnion.mpr ⟨⟨i,⟨b,hn⟩⟩,hm⟩
    · intro hx
      obtain ⟨⟨i,b⟩,hb⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,(bd i).symm ▸ mem_iUnion.mpr
        ⟨b.val,mem_iUnion.mpr ⟨b.property,hb⟩⟩⟩

end Surface.Disk
end
