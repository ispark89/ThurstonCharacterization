/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.HyperbolicSurfaces.Representatives.SphereStraightening

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon
/-! # Baer–Epstein for essential simple curves on a finitely marked sphere

Straighten each curve in its ambient isotopy class using the same
hyperbolic metric. The given unoriented free homotopy then identifies
the two geodesic traces. Transport the resulting isotopy back to the
original sphere.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped Manifold ContDiff OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Curves

attribute [local instance] UniformizedSurface.topology UniformizedSurface.hausdorff
  UniformizedSurface.charted UniformizedSurface.analytic
  Punctured.topology Punctured.hausdorff Punctured.charted Punctured.analytic

private theorem Free.isotopic_on_model_sphere {P : Set Y} {f g : ℝ → Y}
    (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f)) :
    CurveIsotopic P (range f) (range g) := by
  have eg := h.essential ⟨Homeomorph.refl _⟩ fin hf hg ef
  have neg : Surface.FiniteType.Negative Y P :=
    Or.inl ⟨⟨Homeomorph.refl _⟩,le_trans (by decide : 3 ≤ 4) (ef.four_le (Homeomorph.refl _) fin)⟩
  obtain ⟨A,_,⟨D⟩⟩ := External.hyperbolic_uniformization fin neg (positiveId.marked P)
  let B : Punctured P :=
    { X := A.X, cover := D, mark := A.mark,
      straightens := sphere_straightens (Homeomorph.refl _) fin A D }
  obtain ⟨u,su,iu⟩ := B.straightens _ ((Surface.FiniteType.essential_sphere ⟨Homeomorph.refl _⟩).mpr ef)
  obtain ⟨v,sv,iv⟩ := B.straightens _ ((Surface.FiniteType.essential_sphere ⟨Homeomorph.refl _⟩).mpr eg)
  change CurveIsotopic P (range f) (B.trace u) at iu
  change CurveIsotopic P (range g) (B.trace v) at iv
  have free := h.change_curves hf hg (B.simple u su) (B.simple v sv)
    (by rw [B.route_range]; exact iu) (by rw [B.route_range]; exact iv)
  rw [B.unique_trace u v free] at iu
  exact iu.trans iv.symm

variable {S : Type} [TopologicalSpace S] {P : Set S} {f g : ℝ → S}

/-- On a finitely marked sphere, freely homotopic essential simple loops
are ambient isotopic relative to the marks. Reversing direction is allowed. -/
theorem Free.sphere_isotopic (h : Free P f g) (sphere : S ≃ₜ OnePoint ℂ)
    (hf : Simple f) (hg : Simple g) (fin : P.Finite) (ef : EssentialCurve P (range f)) :
    CurveIsotopic P (range f) (range g) := by
  apply (CurveIsotopic.image_iff sphere rfl).mp
  rw [← range_comp,← range_comp]
  exact (h.map_homeo sphere).isotopic_on_model_sphere (hf.map_homeo sphere)
    (hg.map_homeo sphere) (fin.image sphere) (by rw [range_comp]; exact ef.image sphere rfl)

/-- The unoriented free homotopy relation and ambient isotopy relative
to the punctures coincide for essential simple sphere curves. -/
theorem sphere_free_iff_isotopic (sphere : S ≃ₜ OnePoint ℂ)
    (hf : Simple f) (hg : Simple g) (fin : P.Finite) (ef : EssentialCurve P (range f)) :
    Free P f g ↔ CurveIsotopic P (range f) (range g) := by
  let : T2Space S := sphere.symm.t2Space
  exact ⟨fun h => h.sphere_isotopic sphere hf hg fin ef,
    of_iso hf hg (fun t => disjoint_left.mp ef.2.1 (mem_range_self t))⟩

end Surface.Curves
end

