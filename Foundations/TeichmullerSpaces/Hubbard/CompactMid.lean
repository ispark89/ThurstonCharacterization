/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.ConeRestriction
public import Foundations.TeichmullerSpaces.Hubbard.InteriorMid
public import Foundations.TeichmullerSpaces.Hubbard.SquareExcision
public import Foundations.TeichmullerSpaces.Hubbard.GridMinimality

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}

variable [CompactSpace X] [ConnectedSpace X]

/-- Glue the distance and midpoint germs on the excised surface. A finite
exceptional set lets us shrink every patch away from all other cone points
and corner points. The overlap maps on the rest are affine with sign ±1. -/
theorem compact_mid (nz : ∃ x, x ∉ q.zeroLocus) (kp : 0 < K)
    {Y F : Set X} (yc : IsClosed Y) (ff : F.Finite)
    (patch : ∀ x : ↥Y, ∃ (d : ↥Y → ↥Y → ℝ) (m : ↥Y → ↥Y → ↥Y) (U : Set ↥Y),
      U ∈ 𝓝 x ∧ LocalMid d m U ∧
      ∀ y ∈ U, (y ≠ x ∨ x.val ∉ F ∩ frontier Y) → MidRule q K d m y) :
    ∃ B : ShorteningData ↥Y, (∀ x, ∃ V ∈ 𝓝 x, LocalMid B.d B.mid V) ∧
      ∀ x : ↥Y, x.val ∈ interior Y → MidRule q K B.d B.mid x := by
  classical
  let : CompactSpace ↥Y := isCompact_iff_compactSpace.mp yc.isCompact
  let : TopologicalSpace.MetrizableSpace X := by
    let : MetricSpace X := flatMetric nz kp
    infer_instance
  let S := F ∪ singularSet q
  have fs : S.Finite := ff.union (singularSet_finite nz)
  choose d m U un lm localRules using patch
  let V := fun x : ↥Y => U x ∩ (Subtype.val ⁻¹' (S \ {x.val})ᶜ)
  have vn (x) : V x ∈ 𝓝 x := inter_mem (un x) (continuous_subtypeVal.continuousAt
    ((fs.sdiff (t := {x.val})).isClosed.isOpen_compl.mem_nhds (by simp)))
  have agree (x y : ↥Y) (hy : y ∈ V x) : ∃ W ∈ 𝓝 y, ∀ a ∈ W, ∀ b ∈ W,
      d x a b = d y a b ∧ m x a b = m y a b := by
    by_cases e : y = x
    · subst y
      exact ⟨univ,univ_mem,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
    have out : y.val ∉ S := fun h => hy.2 ⟨h,fun eq => e (Subtype.ext eq)⟩
    exact MidRule.agree (fun h => out (Or.inr h)) (localRules x y hy.1 (Or.inl e))
      (localRules y y (mem_of_mem_nhds (un y)) (Or.inr fun h => out (Or.inl h.1)))
  obtain ⟨B,gl⟩ := glue_mid d m V vn (fun x => (lm x).mono inter_subset_left) agree
  refine ⟨B,fun x => ?_,fun x hx => ?_⟩
  · obtain ⟨W,n,l,_⟩ := gl x
    exact ⟨W,n,l⟩
  obtain ⟨W,n,_,e⟩ := gl x
  exact MidRule.congr (localRules x x (mem_of_mem_nhds (un x)) (Or.inr fun h => h.2.2 hx)) n e

end Teichmuller.Hubbard
