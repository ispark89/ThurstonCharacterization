/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.FaceEdges
public import Foundations.RiemannSurfaces.Flat.MeshAssembly

@[expose] public section
/-! # Local angle counts for incident regular rectangles
The germ of an incident tile contributes one open quadrant at a corner,
and two on a side. The sign of its differential permits a quarter turn.
We count only directions realized arbitrarily close to the point. -/
open Complex Set Topology Filter Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat.Mesh
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  {P : Set X} {q : QuadraticDifferential P} {π : ℂ → X}

def quadrant (z : ℂ) : Bool × Bool := (decide (0 < z.re),decide (0 < z.im))
def offAxes (z : ℂ) : Prop := z.re ≠ 0 ∧ z.im ≠ 0

private theorem rotate_quadrant {s : ℂ} (hs : (s^2)^2 = 1) :
    ∃ σ : Bool × Bool → Bool × Bool,
      ∀ z : ℂ, offAxes (s*z) → offAxes z ∧ quadrant (s*z) = σ (quadrant z) := by
  have neg (x : ℝ) (h : x ≠ 0) : decide (x < 0) = !decide (0 < x) := by
    rcases lt_or_gt_of_ne h with e|e
    · simp [e,not_lt.mpr e.le]
    · simp [e,not_lt.mpr e.le]
  rcases sq_eq_one_iff.mp hs with h|h
  · rcases sq_eq_one_iff.mp h with h|h
    · subst s; exact ⟨id,fun z hz => by simpa using hz⟩
    · subst s
      refine ⟨fun p => (!p.1,!p.2),?_⟩
      intro z hz
      simp [offAxes] at hz
      exact ⟨hz,by simp [quadrant,neg _ hz.1,neg _ hz.2]⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans I_sq.symm) with h|h
    · subst s
      refine ⟨fun p => (!p.2,p.1),?_⟩
      intro z hz
      simp [offAxes] at hz
      exact ⟨⟨hz.2,hz.1⟩,by simp [quadrant,neg _ hz.1]⟩
    · subst s
      refine ⟨fun p => (p.2,!p.1),?_⟩
      intro z hz
      simp [offAxes] at hz
      exact ⟨⟨hz.2,hz.1⟩,by simp [quadrant,neg _ hz.2]⟩

private def directions (a b x : ℝ) : Finset Bool :=
  if x = a then {true} else if x = b then {false} else Finset.univ

private theorem directions_card (a b x : ℝ) :
    (directions a b x).card = if x = a ∨ x = b then 1 else 2 := by
  by_cases h : x = a
  · simp [directions,h]
  by_cases e : x = b
  · simp [directions,e,show b ≠ a by rwa [← e]]
  · simp [directions,h,e]

private theorem directions_mem {a b x y : ℝ} (hy : y ∈ Icc a b) (ne : y-x ≠ 0) :
    decide (0 < y-x) ∈ directions a b x := by
  by_cases h : x = a
  · have p : 0 < y-x := by rcases lt_or_gt_of_ne ne with e|e <;> linarith [hy.1]
    simp [directions,h,show a < y by linarith]
  by_cases e : x = b
  · have p : ¬ (b < y) := not_lt.mpr hy.2
    simp [directions,e,p,show b ≠ a by rwa [← e]]
  rw [directions,ite_eq_right h,ite_eq_right e]; exact Finset.mem_univ _

namespace Face
variable (R : Face q π)

def isCorner (y : ℂ) : Prop :=
  ∃ z ∈ closure R.rect, R.f z = y ∧ (z.re = R.a ∨ z.re = R.b) ∧ (z.im = R.c ∨ z.im = R.d)

open Classical in
def angleUnits (y : ℂ) : ℕ :=
  if y ∈ R.closedRegion then (if R.isCorner y then 1 else 2) else 0

private theorem directions_le {z : ℂ} (hz : z ∈ closure R.rect)
    (out : R.f z ∉ R.region) :
    ((directions R.a R.b z.re) ×ˢ (directions R.c R.d z.im)).card ≤ R.angleUnits (R.f z) := by
  classical
  have edge : z ∈ frontier R.rect := ⟨hz,fun h => out (mem_image_of_mem _ (interior_subset h))⟩
  have cl : R.f z ∈ R.closedRegion := ⟨z,hz,rfl⟩
  rw [Finset.card_product,directions_card,directions_card,angleUnits,ite_eq_left cl]
  by_cases c : R.isCorner (R.f z)
  · obtain ⟨w,hw,e,r,i⟩ := c
    have eq := R.inj hw hz e
    subst w
    rw [ite_eq_left r,ite_eq_left i]
    split <;> decide
  rw [ite_eq_right c]
  rcases box_edge R.ab R.cd edge with h|h|h|h <;> simp [h] <;> split <;> decide

theorem angleUnits_pos {y : ℂ} (h : y ∈ R.closedRegion) : 0 < R.angleUnits y := by
  classical
  rw [angleUnits,ite_eq_left h]
  split <;> decide

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X]

/-- All non-axial directions occupied near the given point fit inside
the number of quadrants prescribed by the face incidence. -/
theorem quadrant_bound (loc : IsLocalHomeomorph π)
    {U : Set X} {V : Set ℂ} {φ : X → ℂ} {g : ℂ → X}
    (ou : IsOpen U) (ov : IsOpen V) (mv : MapsTo φ U V)
    (li : LeftInvOn g φ U) (ct : ContinuousOn φ U) (ng : NaturalDevelopment q V g)
    {y : ℂ} (yu : π y ∈ U) (out : y ∉ R.region) :
    ∃ S : Finset (Bool × Bool), S.card ≤ R.angleUnits y ∧
      ∀ᶠ w in 𝓝 y, w ∈ R.closedRegion → offAxes (φ (π w) - φ (π y)) →
        quadrant (φ (π w) - φ (π y)) ∈ S := by
  classical
  by_cases hy : y ∈ R.closedRegion
  · obtain ⟨z,hz,rfl⟩ := hy
    obtain ⟨s,ss,ev⟩ := R.affine_at loc ou ov mv li ct ng hz yu
    obtain ⟨σ,hσ⟩ := rotate_quadrant (s := s) (by rw [ss,R.sq])
    let S := (directions R.a R.b z.re) ×ˢ (directions R.c R.d z.im)
    refine ⟨S.image σ,Finset.card_image_le.trans (R.directions_le hz out),?_⟩
    obtain ⟨r,rp,ball⟩ := Metric.eventually_nhds_iff.mp ev
    let K := closure R.rect ∩ (Metric.ball z r)ᶜ
    have kc : IsCompact K := (box_compact R.ab R.cd).inter_right Metric.isOpen_ball.isClosed_compl
    have cl : IsClosed (R.f '' K) := (kc.image_of_continuousOn (R.ct.mono inter_subset_left)).isClosed
    have miss : R.f z ∉ R.f '' K := by
      rintro ⟨w,hw,e⟩
      have ew := R.inj hw.1 hz e
      exact hw.2 (by rw [ew]; exact Metric.mem_ball_self rp)
    filter_upwards [cl.isOpen_compl.mem_nhds miss] with w hw cw generic
    obtain ⟨t,ht,rfl⟩ := cw
    have near : t ∈ Metric.ball z r := by
      by_contra h
      exact hw ⟨t,⟨ht,h⟩,rfl⟩
    have delta : φ (π (R.f t))-φ (π (R.f z)) = s*(t-z) := by rw [ball near ht,add_sub_cancel_left]
    rw [delta] at generic ⊢
    obtain ⟨h,rot⟩ := hσ _ generic
    rw [rot]
    apply Finset.mem_image_of_mem
    rw [box_closure R.ab R.cd] at ht
    exact Finset.mem_product.mpr
      ⟨directions_mem (show t.re ∈ Icc R.a R.b from ht.1) (by simpa using h.1),
       directions_mem (show t.im ∈ Icc R.c R.d from ht.2) (by simpa using h.2)⟩
  · have cl : IsClosed R.closedRegion := R.closure_eq ▸ isClosed_closure
    refine ⟨∅,by simp,?_⟩
    filter_upwards [cl.isOpen_compl.mem_nhds hy] with w hw h
    exact (hw h).elim

end Face

namespace Tiling
variable [T2Space X] [IsManifold 𝓘(ℂ) ω X] {B : Set ℂ} (T : Tiling q π B)

theorem quadrant_count (loc : IsLocalHomeomorph π)
    {U : Set X} {V : Set ℂ} {φ : X → ℂ} {g : ℂ → X}
    (ou : IsOpen U) (ov : IsOpen V) (mv : MapsTo φ U V)
    (li : LeftInvOn g φ U) (ct : ContinuousOn φ U) (ng : NaturalDevelopment q V g)
    {y : ℂ} (yu : π y ∈ U) (out : ∀ i, y ∉ (T.face i).region)
    (Q : Finset (Bool × Bool))
    (hits : ∀ d ∈ Q, ∃ᶠ w in 𝓝 y, w ∈ B ∧ offAxes (φ (π w) - φ (π y)) ∧
      quadrant (φ (π w) - φ (π y)) = d) :
    Q.card ≤ ∑ i, (T.face i).angleUnits y := by
  classical
  choose S size near using fun i => (T.face i).quadrant_bound loc ou ov mv li ct ng yu (out i)
  have pick : Q ⊆ Finset.univ.biUnion S := by
    intro d hd
    obtain ⟨w,⟨hw,off,rfl⟩,h⟩ := ((hits d hd).and_eventually (Filter.eventually_all.mpr near)).exists
    obtain ⟨i,hi⟩ := mem_iUnion.mp (T.cover.symm ▸ hw : w ∈ ⋃ i, (T.face i).closedRegion)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h i hi off⟩
  exact (Finset.card_le_card pick).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun i _ => size i)))

/-- Every open neighborhood of the natural origin contains a test
point strictly inside each prescribed quadrant. -/
theorem quadrant_near_zero (d : Bool × Bool) {W : Set ℂ} (hW : W ∈ 𝓝 (0:ℂ)) :
    ∃ z ∈ W, offAxes z ∧ quadrant z = d := by
  obtain ⟨ε,ep,ball⟩ := Metric.mem_nhds_iff.mp hW
  let t := ε/4
  let z : ℂ := ⟨if d.1 then t else -t,if d.2 then t else -t⟩
  have tp : 0 < t := by dsimp [t]; linarith
  have mz : z ∈ Metric.ball (0:ℂ) ε := by
    rw [Metric.mem_ball,dist_zero_right]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    have eq : |z.re| + |z.im| = t+t := by
      rcases d with ⟨a,b⟩
      cases a <;> cases b <;> simp [z,abs_of_pos tp]
    rw [eq]; dsimp [t]; linarith
  refine ⟨z,ball mz,?_⟩
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> simp [offAxes,quadrant,z,tp,tp.ne',not_lt.mpr tp.le]

theorem regular_interior_count (loc : IsLocalHomeomorph π) {y : ℂ}
    (reg : π y ∉ singularSet q) (hy : y ∈ interior B) (outside : ∀ i, y ∉ (T.face i).region) :
    4 ≤ ∑ i, (T.face i).angleUnits y := by
  obtain ⟨U,V,φ,g,ou,ov,yu,v0,f0,g0,mv,gu,li,ri,ct,ng,_⟩ := regular_local_development reg
  have card : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
  rw [← card]
  apply T.quadrant_count loc ou ov mv li ct ng yu outside
  intro d hd
  apply Filter.frequently_iff.mpr
  intro A hA
  have W : π '' (A ∩ B) ∈ 𝓝 (π y) :=
    loc.isOpenMap.image_mem_nhds (inter_mem hA (mem_interior_iff_mem_nhds.mp hy))
  have gc := (ng.hol.mdifferentiableAt (ov.mem_nhds v0)).continuousAt
  have near : V ∩ g ⁻¹' (π '' (A ∩ B)) ∈ 𝓝 (0:ℂ) :=
    inter_mem (ov.mem_nhds v0) (gc (by rwa [g0]))
  obtain ⟨z,⟨zv,w,⟨a,b⟩,e⟩,off,eq⟩ := quadrant_near_zero d near
  have tr : φ (π w)-φ (π y) = z := by rw [e,ri zv,f0,sub_zero]
  exact ⟨w,a,b,by rwa [tr],by rwa [tr]⟩

end Tiling
end RiemannSurface.Flat.Mesh
