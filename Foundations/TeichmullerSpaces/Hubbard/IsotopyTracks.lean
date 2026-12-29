/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.BoundedTracks
public import TeichmullerSpace.RelTransport
@[expose] public section

open Surface Surface.FiniteType Thurston Set Filter Topology MeasureTheory
open Quasiconformal.Tensor RiemannSurface.Flat
open scoped Manifold ContDiff
noncomputable section
namespace Teichmuller.Hubbard

attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.analytic
  MarkedRiemannSurface.connected MarkedRiemannSurface.secondCountable

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S} {K L : ℝ} (M N : MarkedRiemannSurface S P)
  {h g : M.X ≃ₜ N.X}

/-- Restrict the relative isotopy of the markings to the punctured source.
The chosen short paths represent its endpoint tracks up to relative homotopy. -/
theorem isotopy_tracks (_fin : P.Finite) (tm : TeichmullerMap M N K h)
    (iso : SurfaceIsotopicRel (M.f.trans g).toContinuousMap N.f.toContinuousMap P)
    {W : Type} [MetricSpace W] (E : C(↥((M.f '' P)ᶜ), W)) (loc : LocalTrackBound (M.f '' P) E) :
    ∃ (G : C(↥((M.f '' P)ᶜ), ↥((M.f '' P)ᶜ))) (H : (ContinuousMap.id _).Homotopy G) (δ : ℝ),
      (∀ x, (G x).val = h.symm (g x.val)) ∧ 0 ≤ δ ∧ ∀ x, ∃ r : Path x (G x),
        (H.evalAt x).Homotopic r ∧ (r.map E.continuous).length ≤ ENNReal.ofReal δ := by
  let : CompactSpace M.X := M.f.compactSpace
  obtain ⟨A,ha⟩ := iso
  have co := tm.2.1.trans (k := (M.f.trans g).toContinuousMap)
    ⟨A.symm,fun t => ha (unitInterval.symm t)⟩
  have rel := (co.postcomp h.symm).precompMarking M.f (Q := M.f '' P) rfl
  have e₀ : (h.symm.toContinuousMap.comp (M.f.trans h).toContinuousMap).comp
      M.f.symm.toContinuousMap = ContinuousMap.id _ := by
    ext x
    change h.symm (h (M.f (M.f.symm x))) = x
    simp
  have e₁ : (h.symm.toContinuousMap.comp (M.f.trans g).toContinuousMap).comp
      M.f.symm.toContinuousMap = (g.trans h.symm).toContinuousMap := by
    ext x
    exact congrArg (fun y => h.symm (g y)) (M.f.apply_symm_apply x)
  rw [e₀,e₁] at rel
  obtain ⟨F,hF⟩ := rel
  let Y := (M.f '' P)ᶜ
  have keep (t : unitInterval) (x : ↥Y) : F (t,x.val) ∈ Y := by
    intro bad
    have hit : F (t,F (t,x.val)) = F (t,x.val) := F.eq_fst t bad
    have e : F (t,x.val) = x.val := (hF t).injective hit
    exact x.property (e ▸ bad)
  let G : C(↥Y,↥Y) := ⟨fun x => ⟨F (1,x.val),keep 1 x⟩,
    (F.continuous.comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩
  let H : (ContinuousMap.id _).Homotopy G := {
    toFun := fun z => ⟨F (z.1,z.2.val),keep z.1 z.2⟩
    continuous_toFun := (F.continuous.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (F.apply_zero x.val)
    map_one_left := fun _ => rfl }
  obtain ⟨δ,dp,short⟩ := bounded_tracks E loc F.toHomotopy.toContinuousMap
  exact ⟨G,H,δ,fun x => F.apply_one x.val,dp,fun x => short x (H.evalAt x) (fun _ => rfl)⟩

end Teichmuller.Hubbard
