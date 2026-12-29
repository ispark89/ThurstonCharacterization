/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Intermediate

@[expose] public section
/-! # Passing local estimates through finite covers -/
open Set Function Filter Topology
noncomputable section
namespace Surface

/-- A covering with finite fibers is closed. Locally the image of a closed
set is a projection with compact second factor, including empty fibers. -/
theorem closed_of_finite_cover {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (cov : IsCoveringMap f) (fin : ∀ p, (f ⁻¹' {p}).Finite) : IsClosedMap f := by
    intro A hA
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨_, U, hxU, hU, _, H, proj⟩ := cov x
    have : Finite ↥(f ⁻¹' {x}) := (fin x).to_subtype
    let B : Set ↥U := (Prod.fst ∘ H) '' (Subtype.val ⁻¹' A)
    have hB : IsClosed B :=
      (isClosedMap_fst_of_compactSpace.comp H.isClosedMap) _
        (hA.preimage continuous_subtypeVal)
    refine ⟨Subtype.val '' Bᶜ, ?_, hU.isOpenMap_subtypeVal _ hB.isOpen_compl, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩ ⟨a, ha, eq⟩
      have mem : a ∈ f ⁻¹' U := by rw [Set.mem_preimage, eq]; exact y.property
      exact hy ⟨⟨a, mem⟩, ha, Subtype.ext ((proj _).trans eq)⟩
    · refine ⟨⟨x, hxU⟩, ?_, rfl⟩
      rintro ⟨a, ha, eq⟩
      exact hx ⟨a.val, ha, (proj a).symm.trans (congrArg Subtype.val eq)⟩

/-- A covering with finite fibers is proper. Locally the image of a closed
set is a projection with compact second factor, including empty fibers. -/
theorem compact_cover_preimage {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (cov : IsCoveringMap f) (fin : ∀ p, (f ⁻¹' {p}).Finite)
    {K : Set X} (hc : IsCompact K) : IsCompact (f ⁻¹' K) := by
  have proper : IsProperMap f := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨cov.continuous, closed_of_finite_cover cov fin, fun x => (fin x).isCompact⟩
  exact proper.isCompact_preimage hc

/-- Uniformize a locally valid factor on a compact space by taking finite maxima. -/
theorem compact_factor {X : Type*} [TopologicalSpace X] {K : Set X}
    (hc : IsCompact K) (P : X → ℝ → Prop)
    (mono : ∀ p r s, r ≤ s → P p r → P p s)
    (loc : ∀ p ∈ K, ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ᶠ y in 𝓝 p, P y k) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ p ∈ K, P p k := by
  refine hc.induction_on
    (p := fun S => ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ p ∈ S, P p k) ?_ ?_ ?_ ?_
  · exact ⟨1 / 2, by norm_num, by norm_num, fun _ h => False.elim h⟩
  · rintro _ _ sub ⟨k, hk, he, h⟩
    exact ⟨k, hk, he, fun p hp => h p (sub hp)⟩
  · rintro _ _ ⟨k, hk, he, h⟩ ⟨l, _, le, g⟩
    refine ⟨max k l, hk.trans_le (le_max_left _ _), max_lt he le, ?_⟩
    rintro p (hp|hp)
    · exact mono p k _ (le_max_left _ _) (h p hp)
    · exact mono p l _ (le_max_right _ _) (g p hp)
  · intro x hx
    obtain ⟨k, hk, he, h⟩ := loc x hx
    exact ⟨{y | P y k}, nhdsWithin_le_nhds h, k, hk, he, fun _ hy => hy⟩

section
variable {X : Type*} [MetricSpace X]

def LocalRate (u : X → X) : Prop :=
  ∀ x : X, ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ a b, dist a x < δ → dist b x < δ → dist (u a) (u b) ≤ k * dist a b

end
end Surface
