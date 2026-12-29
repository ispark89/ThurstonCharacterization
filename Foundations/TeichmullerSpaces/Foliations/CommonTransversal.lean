/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Foliations.CurveCoordinates

@[expose] public section
open Surface Surface.FiniteType
open Surface Thurston Thurston.Sphere Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Thurston.Sphere
noncomputable section
namespace Teichmuller.Foliations

namespace MF
variable {S : Type} [TopologicalSpace S] {P : Set S}

theorem geom_comm (a b : Curve P) : geom a b = geom b a := by
  unfold geom
  congr 2
  ext k
  constructor
  · rintro ⟨A,B,x,y,f,n⟩
    exact ⟨B,A,y,x,by rwa [inter_comm],by rwa [inter_comm]⟩
  · rintro ⟨A,B,x,y,f,n⟩
    exact ⟨B,A,y,x,by rwa [inter_comm],by rwa [inter_comm]⟩

/-- The graph has edges for positive intersection. Positive-length paths are
used even from a vertex to itself, to exclude isolated vertices. -/
def CrossingConnected (P : Set S) : Prop :=
  ∀ a b : Curve P, Relation.TransGen (fun u v => 0 < geom u v) a b

/-- Numerical part of the action of same-sign twists. The second clause
expresses the fact that twisting fixes disjoint test classes. The input b
is arbitrary and need not already cross all components. -/
def PositiveTwists (P : Set S) : Prop :=
  ∀ {n : ℕ} (a : CurveSystem P n) (b : Curve P),
    ∃ tw : (Fin n → ℕ) → Curve P, ∀ e, (∀ j, 0 < e j) → ∀ d,
      |geom (tw e) d - ∑ j, (e j : ℝ) * geom (component a j) b * geom (component a j) d|
        ≤ geom b d ∧
      ((∀ j, geom (component a j) d = 0) → geom (tw e) d = geom b d)

/-- A high single twist adds every new intersection needed from c, preserving
all the old positive intersections with the finite test set. -/
theorem PositiveTwists.add_crossings (tw : PositiveTwists P) {b c : Curve P}
    (pos : 0 < geom c b) (s : Finset (Curve P)) :
    ∃ v : Curve P, ∀ d ∈ s, 0 < geom b d ∨ 0 < geom c d → 0 < geom v d := by
  let a : CurveSystem P 1 := ⟨one_pos,fun _ => c.val,fun _ => c.property,
    fun i j ne => (ne (Subsingleton.elim i j)).elim,
    fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
  obtain ⟨u,est⟩ := tw a b
  have good (d : Curve P) : ∀ᶠ n : ℕ in atTop,
      0 < geom b d ∨ 0 < geom c d → 0 < geom (u (fun _ => n)) d := by
    by_cases p : 0 < geom c d
    · obtain ⟨m,hm⟩ := exists_nat_gt (geom b d / (geom c b * geom c d))
      filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with n h hn
      intro _
      have bound := (abs_le.mp (est (fun _ => n) (fun _ => hn) d).1).1
      simp only [Fin.sum_univ_one,component,a] at bound
      have lt := (div_lt_iff₀ (mul_pos pos p)).mp
        (hm.trans_le (show (m : ℝ) ≤ n by exact_mod_cast h))
      rw [← mul_assoc] at lt
      linarith
    have z := le_antisymm (le_of_not_gt p) (show 0 ≤ geom c d by unfold geom; positivity)
    filter_upwards [eventually_gt_atTop 0] with n hn
    intro h
    rw [(est (fun _ => n) (fun _ => hn) d).2 (fun _ => z)]
    exact h.resolve_right p
  obtain ⟨n,hn⟩ := ((eventually_all_finset s).mpr (fun d _ => good d)).exists
  exact ⟨u (fun _ => n),hn⟩

theorem PositiveTwists.extend (tw : PositiveTwists P) {b a : Curve P}
    (path : Relation.TransGen (fun u v => 0 < geom u v) b a)
    (s : Finset (Curve P)) (h : ∀ d ∈ s, 0 < geom b d) :
    ∃ v : Curve P, (∀ d ∈ s, 0 < geom v d) ∧ 0 < geom v a := by
  classical
  induction path with
  | single e => exact ⟨b,h,e⟩
  | @tail c a _ e ih =>
    obtain ⟨u,keep,hc⟩ := ih
    obtain ⟨v,hv⟩ := tw.add_crossings (show 0 < geom c u by rwa [geom_comm]) (insert a s)
    exact ⟨v,fun d hd => hv d (Finset.mem_insert_of_mem hd) (.inl (keep d hd)),
      hv a (Finset.mem_insert_self _ _) (.inr e)⟩

theorem PositiveTwists.common (tw : PositiveTwists P) (conn : CrossingConnected P)
    (start : Curve P) (s : Finset (Curve P)) : ∃ b : Curve P, ∀ d ∈ s, 0 < geom b d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨start,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨b,h⟩ := ih
    obtain ⟨v,keep,ha⟩ := tw.extend (conn b a) s h
    refine ⟨v,?_⟩
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl|hm
    · exact ha
    · exact keep d hm

theorem PositiveTwists.estimate (tw : PositiveTwists P) (conn : CrossingConnected P) :
    TwistEstimate P := by
  classical
  intro n a
  obtain ⟨b,h⟩ := tw.common conn (component a ⟨0,a.nonempty⟩) (Finset.univ.image (component a))
  obtain ⟨u,hu⟩ := tw a b
  exact ⟨b,fun j => by rw [geom_comm]; exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
    u,fun e p d => (hu e p d).1⟩

theorem density_by_twists (tw : PositiveTwists P) (conn : CrossingConnected P) :
    closure (multi P) = closure (simple P) := closure_multi (tw.estimate conn)

end MF
end Teichmuller.Foliations
end
