/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.Quasiconformal.BeltramiCover

@[expose] public section
open Surface Thurston Thurston.Sphere Filter Topology
open scoped Manifold ContDiff Thurston.Sphere

namespace Surface
variable {S : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]

omit [ConnectedSpace S] [CompactSpace S] in
/-- Every fully marked source of a Thurston map has an atlas in the
project's indexing convention. For at most two preimages the postcritical
set itself is the whole inverse image. -/
theorem full_mark_index (F : ThurstonMap S) :
    ∃ G : ThurstonMap S, G.P = F.f ⁻¹' F.P := by
  by_cases h : 3 ≤ (F.f ⁻¹' F.P).ncard
  · exact prescribe_marks F.sphere F.preimage_finite h
  have inc := Set.ncard_le_ncard F.P_subset_preimage F.preimage_finite
  have count := preimage_count F
  have ge := F.degree_ge_two
  have two : 2 ≤ F.P.ncard := by
    by_contra ne
    rcases (show F.P.ncard = 0 ∨ F.P.ncard = 1 by omega) with e|e
    · rw [e, zero_mul] at count
      omega
    · rw [e, one_mul] at count
      omega
  exact ⟨F, Set.eq_of_subset_of_ncard_le F.P_subset_preimage (by omega) F.preimage_finite⟩

end Surface
