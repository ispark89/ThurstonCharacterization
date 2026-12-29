/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.RoundAnnulus
public import Foundations.TeichmullerSpaces.Labels

@[expose] public section
open Teichmuller.Extremal
/-! # Compact bounds in normalized configuration coordinates

After three labels have been placed at 0, 1 and ∞, the distance ratio
bound gives both a compact ambient box and positive separation of every
pair of finite labels. This compact set stays inside configuration space.
-/
open Surface Thurston Thurston.Sphere Set Function
open scoped Manifold Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Labels
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] {F : ThurstonMap S}

/-- The coordinates of all ε-thick spheres lie in one compact set of
ordered configurations of distinct points in ℂ minus zero and one. -/
theorem compact_bounds (o : OrderSpec F) (hp : 3 ≤ F.P.ncard) (ε : ℝ) (pos : 0 < ε) :
    ∃ K : Set (LabelSpace F), IsCompact K ∧
      (∀ z ∈ K, Injective z ∧ (∀ i, z i ≠ 0) ∧ (∀ i, z i ≠ 1)) ∧
      ∀ z x, Realizes o z x →
        (∀ C, EssentialCurve F.P C → ε ≤ geodesicLength x C) → z ∈ K := by
  obtain ⟨R,hR,bd⟩ := thick_ratio F.sphere F.pcf hp ε pos
  let K := {z : LabelSpace F | ∀ i, ‖z i‖ ≤ R ∧ 1 ≤ R * ‖z i‖ ∧
    1 ≤ R * ‖z i - 1‖ ∧ ∀ j, i ≠ j → 1 ≤ 2 * R * ‖z i - z j‖}
  refine ⟨K,?_,?_,?_⟩
  · apply (isCompact_closedBall (0 : LabelSpace F) R).of_isClosed_subset
    · unfold K
      simp only [ofPred_forall,ofPred_and]
      apply isClosed_iInter
      intro i
      refine (isClosed_le ?_ ?_).inter
        ((isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter ?_))
      all_goals try fun_prop
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
    · intro z hz
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR.le]
      exact fun i => (hz i).1
  · intro z hz
    refine ⟨?_,?_,?_⟩
    · intro i j eq
      by_contra ne
      have h := (hz i).2.2.2 j ne
      norm_num [eq] at h
    · intro i eq
      have h := (hz i).2.1
      norm_num [eq] at h
    · intro i eq
      have h := (hz i).2.2.1
      norm_num [eq] at h
  · rintro z x ⟨m,hm,rfl,a,b,c,d⟩ thick
    have ma : ((0:ℂ) : Y) ∈ m '' F.P := ⟨_,o.a.property,a⟩
    have mb : ((1:ℂ) : Y) ∈ m '' F.P := ⟨_,o.b.property,b⟩
    have mc : (∞ : Y) ∈ m '' F.P := ⟨_,o.c.property,c⟩
    have md (i) : (z i : Y) ∈ m '' F.P := ⟨_,(o.l i).property,d i⟩
    have inj := m.injective.comp (Subtype.val_injective (p := (· ∈ F.P)))
    have diff (i) : o.l i ∉ ({o.a,o.b,o.c} : Set F.P) :=
      show o.l i ∈ ({o.a,o.b,o.c} : Set F.P)ᶜ from o.rest ▸ mem_range_self i
    have one (i) : z i ≠ 1 := fun e => diff i (by
      rw [show o.l i = o.b from inj ((d i).trans ((congrArg OnePoint.some e).trans b.symm))]
      simp)
    have zero (i) : z i ≠ 0 := fun e => diff i (by
      rw [show o.l i = o.a from inj ((d i).trans ((congrArg OnePoint.some e).trans a.symm))]
      simp)
    have neq (i j) (ne : i ≠ j) : z i ≠ z j := fun e =>
      ne (o.l.injective (inj ((d i).trans ((congrArg OnePoint.some e).trans (d j).symm))))
    have bound := bd m hm thick mc
    intro i
    refine ⟨?_,?_,?_,?_⟩
    · simpa using bound 0 1 (z i) ma mb (md i) one_ne_zero
    · simpa using bound 0 (z i) 1 ma (md i) mb (zero i)
    · simpa using bound 1 (z i) 0 mb (md i) ma (one i)
    · intro j ij
      have t := dist_triangle (0:ℂ) (z j) 1
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,zero_sub,norm_neg,norm_one] at t
      linarith [bound (z j) (z i) 0 (md j) (md i) ma (neq i j ij),
        bound (z j) (z i) 1 (md j) (md i) mb (neq i j ij),norm_sub_rev (z j) 1]

end Surface.Labels
end
