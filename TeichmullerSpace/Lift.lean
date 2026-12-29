/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module

public import Mathlib.Topology.Homotopy.Lifting
public import TeichmullerSpace.Covering

@[expose] public section

/-! # Lifting a rel-P isotopy on the complement of the full preimage -/

open Surface

namespace Thurston.ThurstonMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
  [T2Space S] [CompactSpace S] (F : ThurstonMap S)

/-- Given an isotopy H from the identity fixing the postcritical points, lift
H(t, F(x)) with initial value x. The lift takes values in the punctured domain.
Extending it over the removed points is a separate step. -/
theorem liftOnComplement {u : S ≃ₜ S}
    (H : ContinuousMap.HomotopyRel (Homeomorph.refl S).toContinuousMap u.toContinuousMap F.P)
    (hH : ∀ t : unitInterval, IsHomeomorph (fun x : S => H (t, x))) :
    ∃ V : ContinuousMap (unitInterval × ↥(F.f ⁻¹' F.Pᶜ)) ↥(F.f ⁻¹' F.Pᶜ),
      (∀ x, V (0, x) = x) ∧ ∀ t x, F.f (V (t, x)) = H (t, F.f x) := by
  let E := ↥(F.f ⁻¹' F.Pᶜ)
  have outside (t : unitInterval) (x : E) : H (t, F.f x) ∈ F.Pᶜ := by
    intro h
    have he : H (t, H (t, F.f x)) = H (t, F.f x) := H.eq_fst t h
    have he' : H (t, F.f x) = F.f x := (hH t).injective he
    exact x.property (he' ▸ h)
  let G : ContinuousMap (unitInterval × E) ↥(F.Pᶜ) :=
    ⟨fun p => ⟨H (p.1, F.f p.2), outside p.1 p.2⟩,
      (H.continuous.comp
        (continuous_fst.prodMk (F.continuous.comp
          (continuous_subtypeVal.comp continuous_snd)))).subtype_mk _⟩
  let i := ContinuousMap.id E
  have start : ∀ x : E, G (0, x) = F.Pᶜ.restrictPreimage F.f (i x) :=
    fun x => Subtype.ext (H.apply_zero (F.f x))
  refine ⟨F.puncturedCover.liftHomotopy G i start,
    F.puncturedCover.liftHomotopy_zero G i start, ?_⟩
  intro t x
  exact congrArg Subtype.val (congrFun (F.puncturedCover.liftHomotopy_lifts G i start) (t, x))

end Thurston.ThurstonMap
