/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.DescendedEquation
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
open Surface.Isotopy
variable [CompactSpace S]

theorem compact_descent (fin : P.Finite) :
    ∃ G : tensors M.X → (M.X ≃ₜ M.X),
      Tendsto (fun η => (G η).toContinuousMap) (𝓝 0)
        (𝓝 (Homeomorph.refl M.X).toContinuousMap) ∧
      ∀ᶠ η in 𝓝 (0 : tensors M.X), EqOn (H.motion η) id (closure lowerDomain) →
        (∀ x ∈ M.f '' P, G η x = x) ∧ Solves (asBall η) (G η) := by
  let : CompactSpace M.X := M.f.compactSpace
  let j (x : H.model.X) := M.f (H.model.mark x).val
  have emb : IsOpenEmbedding j := M.f.isOpenEmbedding.comp
    (fin.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp H.model.mark.isOpenEmbedding)
  have ran : range j = (M.f '' P)ᶜ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩ ⟨s,hs,e⟩
      exact (H.model.mark y).property (M.f.injective e ▸ hs)
    · intro hx
      have n : M.f.symm x ∉ P := fun h => hx ⟨_,h,M.f.apply_symm_apply _⟩
      refine ⟨H.model.mark.symm ⟨_,n⟩,?_⟩
      unfold j
      rw [Homeomorph.apply_symm_apply]
      exact M.f.apply_symm_apply _
  obtain ⟨g,t,e⟩ := H.punctured_limit
  obtain ⟨G,u,b⟩ := extend_family (fin.image M.f) emb ran t
  refine ⟨G,u,?_⟩
  filter_upwards [b,e,ball_mem_nhds (0 : tensors M.X) zero_lt_one] with η h a sm fix
  refine ⟨h.1,H.descended_solves fin (mem_ball_zero_iff.mp sm) fix _ ?_⟩
  intro z hz
  exact (h.2 (H.cover.proj z)).trans (congrArg j (a fix z hz))

theorem descent (fin : P.Finite) (neg : Negative S P) : H.Descent := by
  obtain ⟨G,t,e⟩ := H.compact_descent fin
  obtain ⟨U,nu,iso⟩ := identity_neighborhood_of_negative M fin neg
  let F (η : tensors M.X) := (M.f.trans (G η)).trans M.f.symm
  have l : Tendsto (fun η => (F η).toContinuousMap) (𝓝 0)
      (𝓝 (Homeomorph.refl S).toContinuousMap) := by
    have p := (ContinuousMap.continuous_precomp M.f.toContinuousMap).continuousAt.tendsto.comp t
    have q := (ContinuousMap.continuous_postcomp M.f.symm.toContinuousMap).continuousAt.tendsto.comp p
    have a : M.f.symm.toContinuousMap.comp ((Homeomorph.refl M.X).toContinuousMap.comp
        M.f.toContinuousMap) = (Homeomorph.refl S).toContinuousMap := by
      ext x
      exact M.f.symm_apply_apply x
    rw [a] at q
    exact q
  filter_upwards [l.eventually nu,e,ball_mem_nhds (0 : tensors M.X) zero_lt_one] with η h a sm fix
  obtain ⟨pres,sol⟩ := a fix
  have points (x : S) (hx : x ∈ P) : F η x = x := by
    change M.f.symm (G η (M.f x)) = x
    rw [pres _ (mem_image_of_mem M.f hx),M.f.symm_apply_apply]
  have path := (iso (F η) h points).postcomp M.f
  have eq : M.f.toContinuousMap.comp (F η).toContinuousMap =
      (M.f.trans (G η)).toContinuousMap := by
    ext x
    exact M.f.apply_symm_apply (G η (M.f x))
  rw [eq] at path
  have rel : SurfaceIsotopicRel (M.f.trans (G η)).toContinuousMap M.f.toContinuousMap P := path
  have pos := Teichmuller.Hubbard.orientation_of_isotopic rel M.orientation
  exact (classMap_fiber M (mem_ball_zero_iff.mp sm)).mpr
    ⟨⟨G η,pos,rel,asBall η,sol⟩,Subtype.ext (asBall_val (mem_ball_zero_iff.mp sm))⟩

end HyperbolicMotionData

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]
  {P : Set S}

/-- Gardiner's existence theorem for all marked surfaces of negative Euler characteristic. -/
theorem existence_negative (fin : P.Finite) (neg : Negative S P)
    (M N : MarkedRiemannSurface S P) :
    ∃ K : ℝ, ∃ h : M.X ≃ₜ N.X, TeichmullerMap M N K h := by
  obtain ⟨H⟩ := hyperbolic_motion_exists (M := M) fin neg
  exact H.existence_of_descent N fin neg (H.descent fin neg)

end Teichmuller.Gardiner
end
