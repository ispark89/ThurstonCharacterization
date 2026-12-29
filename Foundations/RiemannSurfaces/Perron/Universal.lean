/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Perron.Surface
public import Foundations.SurfaceTopology.Epstein.EpsteinCountableCover
public import TeichmullerSpace.Uniqueness
public import Foundations.HyperbolicSurfaces.Collar.Cylinder
@[expose] public section

open Topology TopologicalSpace Filter Set Metric Complex Surface
open scoped Manifold ContDiff Classical
noncomputable section
namespace Uniformization.Perron

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [ChartedSpace ℂ X]
  {p : E → X} (h : IsCoveringMap p)

def liftChart (x : E) := (h.isLocalHomeomorph.localInverseAt x).symm.trans (chartAt ℂ (p x))

@[instance_reducible] def liftAtlas (h : IsCoveringMap p) : ChartedSpace ℂ E where
  atlas := range (liftChart h)
  chartAt := liftChart h
  mem_chart_source x := by
    refine ⟨h.isLocalHomeomorph.self_mem_localInverseAt_target,?_⟩
    change (h.isLocalHomeomorph.localInverseAt x).symm x ∈ (chartAt ℂ (p x)).source
    rw [IsLocalHomeomorph.localInverseAt_symm]
    exact mem_chart_source _ _
  chart_mem_atlas _ := mem_range_self _

lemma lift_apply (x y : E) : liftChart h x y = chartAt ℂ (p x) (p y) := by
  change chartAt ℂ (p x) ((h.isLocalHomeomorph.localInverseAt x).symm y) = _
  rw [IsLocalHomeomorph.localInverseAt_symm]

lemma lift_inv (x : E) {w : ℂ} (m : w ∈ (liftChart h x).target) :
    p ((liftChart h x).symm w) = (chartAt ℂ (p x)).symm w := by
  have b := (liftChart h x).map_target m
  have u : p ((liftChart h x).symm w) ∈ (chartAt ℂ (p x)).source := by
    have t := b.2
    change (h.isLocalHomeomorph.localInverseAt x).symm ((liftChart h x).symm w) ∈ (chartAt ℂ (p x)).source at t
    rw [IsLocalHomeomorph.localInverseAt_symm] at t
    exact t
  rw [← (chartAt ℂ (p x)).left_inv u,← lift_apply h x,(liftChart h x).right_inv m]

variable [IsManifold 𝓘(ℂ) ω X]

lemma lift_manifold (h : IsCoveringMap p) : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω E _ (liftAtlas h) := by
  have aux (x y : E) : ContDiffOn ℂ ω (liftChart h y ∘ (liftChart h x).symm)
      ((liftChart h x).symm.trans (liftChart h y)).source := by
    intro w hw
    have m : w ∈ (chartAt ℂ (p x)).target := hw.1.1
    have t := hw.2.2
    change (h.isLocalHomeomorph.localInverseAt y).symm ((liftChart h x).symm w) ∈ (chartAt ℂ (p y)).source at t
    rw [IsLocalHomeomorph.localInverseAt_symm,lift_inv h x hw.1] at t
    have b := change_analytic (chart_mem_atlas ℂ (p y)) (chart_mem_atlas ℂ (p x)) m t
    apply ContDiffAt.contDiffWithinAt
    apply b.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(liftChart h x).open_target.mem_nhds hw.1] with z hz
    rw [Function.comp_apply,lift_apply,lift_inv h x hz]
    rfl
  refine @IsManifold.mk ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω E _ (liftAtlas h) (@HasGroupoid.mk ℂ _ E _ (liftAtlas h) _ ?_)
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨fun z hz => ((aux x y) z hz.1).mono (fun _ a => a.1),
    fun z hz => ((aux y x) z hz.1).mono (fun _ a => a.1)⟩

theorem lift_hol (h : IsCoveringMap p) :
    letI := liftAtlas h
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p := by
  let := liftAtlas h
  let := lift_manifold h
  intro x
  refine (Thurston.inCharts (f := p) (mem_chart_source ℂ x)
    (mem_chart_source ℂ (p x))).mpr ⟨h.continuous.continuousAt,?_⟩
  apply differentiableAt_id.congr_of_eventuallyEq
  filter_upwards [(liftChart h x).open_target.mem_nhds (mem_chart_target ℂ x)] with z hz
  exact (lift_apply h x _).symm.trans ((liftChart h x).right_inv hz)

theorem analytic_universal [T2Space X] [ConnectedSpace X] [SecondCountableTopology X] :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : SimplyConnectedSpace Y)
      (_ : ChartedSpace ℂ Y) (_ : SecondCountableTopology Y) (_ : IsManifold 𝓘(ℂ) ω Y)
      (q : Y → X), IsCoveringMap q ∧ Function.Surjective q ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q := by
  let : ChartedSpace Plane ℂ := Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.chartedSpace
  let : ChartedSpace Plane X := ChartedSpace.comp Plane ℂ X
  obtain ⟨Y,t,s,c,_,b,q,h,u⟩ := Epstein.exists_countable_universal X
  exact ⟨Y,t,s,c,liftAtlas h,b,lift_manifold h,q,h,u,lift_hol h⟩
end Uniformization.Perron
