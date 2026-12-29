/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.RelativeIsotopyBridge
public import Foundations.SurfaceTopology.Disk.ControlledVertexCorrection
@[expose] public section
open Set Function Topology Filter Surface
noncomputable section
namespace Surface.Disk
variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace Plane S] {P : Set S}

/- Inverse interpolation cannot send an exterior point into the inner disk. -/
omit [T2Space S] [CompactSpace S] [ChartedSpace Plane S] in
theorem inverse_interpolation_exterior (O B : IsotopyCell S) (h : S ≃ₜ S)
    (inc : MapsTo h B.A O.A) (f : UnitDisk ≃ₜ UnitDisk)
    (fc : ∀ x (hx : x ∈ B.A), (O.e (f (O.e.symm ⟨h x,inc hx⟩))).val = x)
    (x : S) (xb : x ∉ B.A) (xo : h x ∈ O.A) :
    (O.e (f (O.e.symm ⟨h x,xo⟩))).val ∈ O.A \ B.A := by
  refine ⟨Subtype.property _,fun hy => ?_⟩
  let y := (O.e (f (O.e.symm ⟨h x,xo⟩))).val
  have eq : (⟨h y,inc hy⟩ : O.A) = ⟨h x,xo⟩ :=
    O.e.symm.injective (f.injective (O.e.injective (Subtype.ext (fc y hy))))
  exact xb ((h.injective (congrArg Subtype.val eq)) ▸ hy : x ∈ B.A)

omit [ChartedSpace Plane S] in
/-- Tests may cut the inner disk arbitrarily. Only the transition region
must be contained in the target when the test reaches it. -/
theorem annular_extension_guarded (O B : IsotopyCell S)
    (bs : B.A ⊆ interior O.A) (pB : (O.e diskCenter).val ∈ interior B.A)
    {J : Type} [Finite J] (D U : J → Set S) (dc : ∀ j, IsCompact (D j))
    (guard : ∀ j, O.A \ B.A ⊆ U j ∨ Disjoint (D j \ interior B.A) O.A) :
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g →
      ∃ (inc : MapsTo h B.A O.A) (f : UnitDisk ≃ₜ UnitDisk),
        (∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z) ∧
        (∀ x (hx : x ∈ B.A), (O.e (f (O.e.symm ⟨h x,inc hx⟩))).val = x) ∧
        ∀ j x, x ∈ D j → x ∉ B.A → ∀ hx : h x ∈ interior O.A,
          (O.e (f (O.e.symm ⟨h x,interior_subset hx⟩))).val ∈ U j := by
  have ev : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ j, O.A \ B.A ⊆ U j ∨ MapsTo g (D j \ interior B.A) O.Aᶜ := by
    apply eventually_all.mpr
    intro j
    rcases guard j with a|a
    · exact Eventually.of_forall fun _ => Or.inl a
    exact (ContinuousMap.eventually_mapsTo (f := (Homeomorph.refl S).toContinuousMap)
      ((dc j).diff isOpen_interior) O.closed.isOpen_compl
      (fun _ hx hy => disjoint_left.mp a hx hy)).mono fun _ e => Or.inr e
  filter_upwards [vertex_inverse_extension_eventually O B bs pB,ev] with g ge gt h he
  subst g
  obtain ⟨inc,f,ff,fc⟩ := ge h rfl
  have m : MapsTo h B.A O.A := fun _ hx => interior_subset (inc hx)
  refine ⟨m,f,ff,fc,?_⟩
  intro j x xd xb xo
  rcases gt j with a|a
  · exact a (inverse_interpolation_exterior O B h m f fc x xb (interior_subset xo))
  exact (a ⟨xd,fun e => xb (interior_subset e)⟩ (interior_subset xo)).elim
end Surface.Disk
end
