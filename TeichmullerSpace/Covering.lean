/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Mathlib.Topology.Covering.Basic
public import TeichmullerSpace.ThurstonMap

@[expose] public section

/-! # The unbranched cover over the punctured sphere -/

open Surface Topology

namespace Thurston.ThurstonMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S] (F : ThurstonMap S)

/-- The numerical degree is the actual number of sheets away from P. -/
theorem card_fiber_off_P {y : S} (hy : y ∉ F.P) :
    (F.f ⁻¹' {y}).ncard = F.degree := by
  rw [Set.ncard_eq_toFinset_card _ (F.fiber_finite y), ← F.degree_formula y]
  symm
  calc
    _ = ∑ _x ∈ (F.fiber_finite y).toFinset, 1 := by
      apply Finset.sum_congr rfl
      intro x hx
      have eq : F.f x = y := (F.fiber_finite y).mem_toFinset.mp hx
      exact F.localDegree_one_off_preimage (by rwa [eq])
    _ = _ := by simp

theorem localHomeomorph_off_P : IsLocalHomeomorphOn F.f (F.f ⁻¹' F.Pᶜ) := by
  apply IsLocalHomeomorphOn.mk
  intro x hx
  have h := F.model x
  rw [F.localDegree_one_off_preimage hx] at h
  obtain ⟨_, c, b, _, _, hcx, hbx, h0, h0', hnear⟩ := h
  obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp hnear
  have hc : c x ∈ b.target := by
    rw [h0, ← h0']
    exact b.map_source hbx
  refine ⟨(c.trans b.symm).restrOpen U ho, ⟨⟨hcx, hc⟩, hxU⟩, ?_⟩
  intro y hy
  obtain ⟨_, hyb, hyc⟩ := hU hy.2
  change F.f y = b.symm (c y)
  rw [pow_one] at hyc
  rw [← hyc, b.left_inv hyb]

variable [T2Space S] [CompactSpace S]

/-- The domain omits the full preimage of the postcritical set. -/
theorem covering_off_P : IsCoveringMapOn F.f F.Pᶜ :=
  F.continuous.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => F.fiber_finite y) F.localHomeomorph_off_P

theorem puncturedCover : IsCoveringMap (F.Pᶜ.restrictPreimage F.f) :=
  F.covering_off_P.isCoveringMap_restrictPreimage

end Thurston.ThurstonMap
