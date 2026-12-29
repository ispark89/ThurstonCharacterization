/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.DeckCommutation
@[expose] public section
open Set Filter Topology MeasureTheory Metric Function Surface Surface.FiniteType
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
namespace Teichmuller.Gardiner
open Quasiconformal.Tensor
attribute [local instance] MarkedRiemannSurface.topology MarkedRiemannSurface.charted
  MarkedRiemannSurface.hausdorff MarkedRiemannSurface.secondCountable
  MarkedRiemannSurface.connected MarkedRiemannSurface.analytic
attribute [local instance] UniformizedSurface.topology UniformizedSurface.charted
  UniformizedSurface.hausdorff UniformizedSurface.analytic
namespace HyperbolicMotionData
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {M : MarkedRiemannSurface S P}
open Collar
variable (H : HyperbolicMotionData M)
open Surface.Beltrami
open Thurston Thurston.Sphere
open scoped OnePoint
open Quasiconformal.AhlforsBers (normalizedSolution_joint_continuous zero_solution_map)

theorem motion_joint_zero (z : ℂ) :
    Tendsto (fun x : tensors M.X × ℂ => H.motion x.1 x.2) (𝓝 (0,z)) (𝓝 z) := by
  have t : Tendsto (fun x : tensors M.X × ℂ => (H.parameters.lift x.1,(x.2:Y)))
      (𝓝 (0,z)) (𝓝 ((0:Coeff),(z:Y))) := by
    simpa using (show Continuous (fun x : tensors M.X × ℂ =>
      (H.parameters.lift x.1,(x.2:Y))) from
      (H.parameters.lift.continuous.comp continuous_fst).prodMk
        (OnePoint.continuous_coe.comp continuous_snd)).tendsto (0,z)
  have a := (normalizedSolution_joint_continuous 0 (by simp) (z:Y)).tendsto.comp t
  change Tendsto _ _ (𝓝 ((solutionMap 0).val (z:Y))) at a
  rw [zero_solution_map] at a
  have b := (south.continuousAt (show (z:Y) ∈ south.source by rw [south_source]; simp)).tendsto.comp a
  rw [south_coe] at b
  exact b

theorem punctured_limit :
    ∃ g : tensors M.X → (H.model.X ≃ₜ H.model.X),
      Tendsto (fun η => (g η).toContinuousMap) (𝓝 0)
        (𝓝 (Homeomorph.refl H.model.X).toContinuousMap) ∧
      ∀ᶠ η in 𝓝 (0 : tensors M.X), EqOn (H.motion η) id (closure lowerDomain) →
        ∀ z ∈ halfPlane, g η (H.cover.proj z) = H.cover.proj (H.motion η z) := by
  classical
  have ex (η : tensors M.X) : ∃ g : H.model.X ≃ₜ H.model.X,
      (‖η‖ < 1 ∧ EqOn (H.motion η) id (closure lowerDomain) ∧
        ∀ z ∈ halfPlane, g (H.cover.proj z) = H.cover.proj (H.motion η z)) ∨
      (¬ (‖η‖ < 1 ∧ EqOn (H.motion η) id (closure lowerDomain)) ∧ g = Homeomorph.refl _) := by
    by_cases h : ‖η‖ < 1 ∧ EqOn (H.motion η) id (closure lowerDomain)
    · obtain ⟨g,e⟩ := H.punctured_descent h.1 h.2
      exact ⟨g,.inl ⟨h.1,h.2,e⟩⟩
    exact ⟨_,.inr ⟨h,rfl⟩⟩
  choose g hg using ex
  refine ⟨g,?_,?_⟩
  · apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K cp U op maps
    have ev : ∀ᶠ η : tensors M.X in 𝓝 0, ∀ y ∈ K, g η y ∈ U := by
      apply cp.eventually_forall_of_forall_eventually
      intro y hy
      obtain ⟨z,hz,rfl⟩ := H.cover.onto y
      let p := fun w : halfPlane => H.cover.proj w
      let q := Prod.map (id : tensors M.X → tensors M.X) p
      let w : halfPlane := ⟨z,hz⟩
      have qo : IsOpenMap q := (Homeomorph.refl (tensors M.X)).isOpenMap.prodMap H.cover.covering.isOpenMap
      have qc : Continuous q := continuous_id.prodMap H.cover.covering.continuous
      rw [← show q (0,w) = (0,H.cover.proj z) from rfl,← qo.map_nhds_eq qc.continuousAt,
        eventually_map]
      have c : ContinuousAt H.cover.proj z :=
        H.cover.holomorphic.continuousOn.continuousAt
          ((show IsOpen halfPlane from isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      have t := (H.motion_joint_zero z).comp
        (show Tendsto (fun x : tensors M.X × halfPlane => (x.1,x.2.val))
          (𝓝 (0,w)) (𝓝 (0,z)) from
          (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).tendsto (0,w))
      have m : H.cover.proj z ∈ U := maps hy
      filter_upwards [(c.tendsto.comp t).eventually (op.eventually_mem m),
        (H.cover.covering.continuous.comp continuous_snd).continuousAt.eventually
          (op.eventually_mem m)] with x a b
      change g x.1 (H.cover.proj x.2.val) ∈ U
      rcases hg x.1 with e | e
      · rw [e.2.2 _ x.2.property]
        exact a
      · rw [e.2]
        exact b
    exact ev.mono fun _ h _ m => h _ m
  · filter_upwards [ball_mem_nhds (0 : tensors M.X) zero_lt_one] with η sm fix
    exact ((hg η).resolve_right (fun h => h.1 ⟨mem_ball_zero_iff.mp sm,fix⟩)).2.2

end HyperbolicMotionData
end Teichmuller.Gardiner
end
