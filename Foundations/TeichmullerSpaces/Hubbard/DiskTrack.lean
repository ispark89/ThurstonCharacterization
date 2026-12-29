/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.TrackRadial
public import Foundations.TeichmullerSpaces.Hubbard.TrackSplit

@[expose] public section
open Set Filter Topology Complex
noncomputable section
namespace Teichmuller.Hubbard

variable {R C : ℝ} {m : Bool} {W : Type} [MetricSpace W]
  {E : C(↥(TrackDisk R m), W)}
namespace TrackDisk

/-- A path admits representatives after contraction by u² with image length O(u).
The constant may depend on the original path. -/
def Contracts (E : C(↥(TrackDisk R m), W)) {a b : ↥(TrackDisk R m)} (p : Path a b) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, ∀ hu : u ∈ Ioc 0 1,
    ∃ r : Path (shrink hu a) (shrink hu b), (p.map (shrink hu).continuous).Homotopic r ∧
      (r.map E.continuous).length ≤ ENNReal.ofReal (B*u)

theorem contracts {a b : ↥(TrackDisk R m)} (p : Path a b) (cp : 0 ≤ C)
    (lip : Control E C) : Contracts E p := by
  refine split_paths (Contracts E) ?_ ?_ p
  · rintro x y z r s t ⟨A,ap,ar⟩ ⟨B,bp,br⟩ eq
    refine ⟨A+B,add_nonneg ap bp,?_⟩
    intro u hu
    obtain ⟨v,hv,lv⟩ := ar u hu
    obtain ⟨w,hw,lw⟩ := br u hu
    refine ⟨v.trans w,(eq.map (shrink hu)).trans ?_,?_⟩
    · rw [Path.map_trans]
      exact hv.hcomp hw
    rw [Path.map_trans,Path.length_trans,add_mul,ENNReal.ofReal_add
      (mul_nonneg ap hu.1.le) (mul_nonneg bp hu.1.le)]
    exact add_le_add lv lw
  intro x y r s eq seg
  let d := fun v : unitInterval => density m C (s v)
  have cd : Continuous d := (density_cont C).comp s.continuous
  obtain ⟨t,_,maxd⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cd.continuousOn
  have dt : 0 ≤ d t := density_nonneg m cp _
  refine ⟨d t * dist x y,mul_nonneg dt dist_nonneg,?_⟩
  intro u hu
  let P := s.map (shrink hu).continuous
  refine ⟨P,eq.map _,?_⟩
  apply length_local
  intro v
  filter_upwards [P.continuous.continuousAt.eventually (lip (P v))] with w h vw
  apply le_trans h
  have sm : density m C (P v) * u ≤ d t :=
    (density_scale hu cp (s v)).trans (maxd (mem_univ v))
  have dd : dist (P w) (P v) ≤ u^2 * (dist x y * (w.val-v.val)) := by
    change dist (u^2 • (s w:ℂ)) (u^2 • (s v:ℂ)) ≤ _
    rw [dist_eq_norm,← smul_sub,norm_smul_of_nonneg (sq_nonneg u)]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact seg v w vw) (sq_nonneg u)
  refine (mul_le_mul_of_nonneg_left dd (density_nonneg m cp _)).trans ?_
  calc
    _ = (density m C (P v) * u) * dist x y * u * (w.val - v.val) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right sm dist_nonneg) hu.1.le) (sub_nonneg.mpr vw)
end TrackDisk

/-- The two radial tracks have uniformly bounded length. Shrink a polygonal
representative enough to absorb its own length, even for arbitrary winding. -/
theorem disk_track (rp : 0 < R) (cp : 0 ≤ C) (E : C(↥(TrackDisk R m), W))
    (lip : ∀ z : ↥(TrackDisk R m), ∀ᶠ w in 𝓝 z,
      dist (E w) (E z) ≤ (if m then C / Real.sqrt ‖z.val‖ else C) * dist w z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a b : ↥(TrackDisk R m)) (p : Path a b), ∃ r : Path a b,
      p.Homotopic r ∧ (r.map E.continuous).length ≤ ENNReal.ofReal B := by
  rcases cp.eq_or_lt with h|pos
  · subst C
    refine ⟨0,le_rfl,fun a b p => ⟨p,Path.Homotopic.refl _,?_⟩⟩
    apply TrackDisk.length_local
    intro u
    filter_upwards [p.continuous.continuousAt.eventually (lip (p u))] with v h _
    simpa using h
  let K := 2*C*(R + Real.sqrt R)
  have kp : 0 < K := by unfold K; positivity
  refine ⟨K+K+K,by positivity,?_⟩
  intro a b p
  obtain ⟨A,ap,prop⟩ := TrackDisk.contracts p cp (E := E) lip
  let u := min 1 (K / (A+1))
  have hu : u ∈ Ioc 0 1 := ⟨by unfold u; positivity,min_le_left _ _⟩
  have bound : A*u ≤ K := by
    have h := (le_div_iff₀ (show 0 < A+1 by positivity)).mp
      (show u ≤ K/(A+1) from min_le_right _ _)
    linarith [hu.1]
  obtain ⟨r,hr,lr⟩ := prop u hu
  let F := TrackDisk.radial (R := R) (m := m) hu
  refine ⟨((F.evalAt a).trans r).trans (F.evalAt b).symm,?_,?_⟩
  · have sq := endpoint_homotopy F p
    have eq : p.map (ContinuousMap.id _).continuous = p := by ext; rfl
    rw [eq] at sq
    exact sq.trans (((Path.Homotopic.refl _).hcomp hr).hcomp (Path.Homotopic.refl _))
  erw [Path.map_trans,Path.map_trans,← Path.map_symm,Path.length_trans,Path.length_trans,
    Path.length_symm,ENNReal.ofReal_add (by positivity) kp.le,ENNReal.ofReal_add kp.le kp.le]
  exact add_le_add (add_le_add (TrackDisk.radial_bound hu cp lip a)
    (lr.trans (ENNReal.ofReal_le_ofReal bound))) (TrackDisk.radial_bound hu cp lip b)
end Teichmuller.Hubbard
