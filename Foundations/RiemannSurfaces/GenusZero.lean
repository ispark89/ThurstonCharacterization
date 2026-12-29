/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Uniformization

@[expose] public section
/-! # Uniformization in genus zero

Use finite-type uniformization for the genus-zero case. This module
does not import Teichmüller existence. The alternative proof is
retained separately in SphereQuadratic. -/
open Surface Thurston Thurston.Sphere Filter Topology Set
open scoped Manifold ContDiff Thurston.Sphere OnePoint
namespace Surface
noncomputable section
namespace SphereUniformization
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

def realChart (c : OpenPartialHomeomorph X ℂ) : OpenPartialHomeomorph X Plane :=
  c.trans frame.toHomeomorph.toOpenPartialHomeomorph

local instance realCharts : ChartedSpace Plane X where
  atlas := realChart '' atlas ℂ X
  chartAt x := realChart (chartAt ℂ x)
  mem_chart_source x := ⟨mem_chart_source ℂ x, trivial⟩
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas ℂ x)

omit [T2Space X] in
theorem transitions {a b : OpenPartialHomeomorph X ℂ}
    (ha : a ∈ atlas ℂ X) (hb : b ∈ atlas ℂ X) :
    AnalyticOnNhd ℂ (a.symm.trans b) (a.symm.trans b).source := by
  have h := StructureGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ)) ha hb
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have hh : ContDiffOn ℂ ω (a.symm.trans b) (a.symm.trans b).source := by
    simpa only [contDiffPregroupoid, mfld_simps] using h.1
  intro z hz
  exact (hh.contDiffAt ((a.symm.trans b).open_source.mem_nhds hz)).analyticAt

omit [T2Space X] in
theorem sameOrientation {a b : OpenPartialHomeomorph X ℂ}
    (ha : a ∈ atlas ℂ X) (hb : b ∈ atlas ℂ X) (x : X)
    (ax : x ∈ a.source) (bx : x ∈ b.source) : SameOrientation x a b := by
  let u := a.symm.trans b
  let v := b.symm.trans a
  have hz : a x ∈ u.source :=
    ⟨a.map_source ax, show a.symm (a x) ∈ b.source by rwa [a.left_inv ax]⟩
  have h := transitions ha hb (a x) hz
  have d := (transitions hb ha (u (a x)) (u.map_source hz)).differentiableAt
  have he : v ∘ u =ᶠ[𝓝 (a x)] id := by
    filter_upwards [u.open_source.mem_nhds hz] with y hy using u.left_inv hy
  refine ((SameOrientation.of_inverse h d he).chart a ax rfl).congr .rfl ?_
  filter_upwards [a.open_source.mem_nhds ax] with y hy
  exact congrArg b (a.left_inv hy)

omit [T2Space X] in
theorem oriented {b : OpenPartialHomeomorph X ℂ} (hb : b ∈ atlas ℂ X) : OrientedChart b := by
  apply (orientedChart_iff _).mpr
  rintro _ ⟨a, ha, rfl⟩ x ax bx
  refine (sameOrientation ha hb x ax.1 bx).congr ?_ .rfl
  exact Eventually.of_forall fun y => (frame.symm_apply_apply (a y)).symm

variable [SecondCountableTopology X]

local instance orientation : OrientedSurface X where
  compatible := by
    rintro a ha _ ⟨b,hb,rfl⟩
    exact oriented hb a ha

omit [SecondCountableTopology X] in
omit [T2Space X] in
theorem id_marking : IsOrientationPreservingMarking (Homeomorph.refl X) := by
  intro c hc d hd
  simpa only [Homeomorph.refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.trans_refl] using
    oriented hd c hc

variable [ConnectedSpace X] [CompactSpace X]
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted

/-- The spherical branch of the unified uniformization theorem applied
to the identity marking on the given complex surface. -/
theorem uniform_of_finite_uniformization (sphere : Nonempty (X ≃ₜ Y)) :
    ∃ e : X ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := by
  let M : MarkedRiemannSurface X (∅ : Set X) :=
    { X := X, f := Homeomorph.refl X, orientation := id_marking }
  exact (Surface.External.spherical_uniformization finite_empty M) ⟨rfl, Or.inl sphere⟩
end SphereUniformization
end
/-- A compact connected Riemann surface homeomorphic to the sphere
is biholomorphic to the Riemann sphere. -/
theorem External.genus_zero_uniformization {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (sphere : Nonempty (X ≃ₜ Y)) :
    ∃ e : X ≃ₜ Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm :=
  SphereUniformization.uniform_of_finite_uniformization sphere

theorem uniformizable_of_sphere {S : Type} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ConnectedSpace S] [ChartedSpace Plane S]
    [OrientedSurface S] {P : Set S} (sphere : Nonempty (S ≃ₜ Y))
    (M : MarkedRiemannSurface S P) : Uniformizable M := by
  let := M.topology
  let := M.hausdorff
  let := M.secondCountable
  let := M.connected
  let := M.charted
  let := M.analytic
  let e := M.f.symm.trans sphere.some
  let := e.symm.compactSpace
  exact External.genus_zero_uniformization (X := M.X) ⟨e⟩

end Surface
