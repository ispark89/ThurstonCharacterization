/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinFour
public import Foundations.SurfaceTopology.Epstein.EpsteinPunctured
public import Foundations.SurfaceTopology.Epstein.EpsteinRecognition

/-! # Recognition criteria and two-chart models -/
@[expose] public section
open Surface.Bigon
open Set Function Topology Surface Thurston Thurston.Sphere
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

def TwoPlanes (M : Type) [TopologicalSpace M] : Prop :=
  ∃ f g : ℂ → M, IsOpenEmbedding f ∧ IsOpenEmbedding g ∧ range f ∪ range g = univ

theorem two_of_sphere {M : Type} [TopologicalSpace M] (e : M ≃ₜ Y) : TwoPlanes M := by
  obtain ⟨h,_,hz⟩ := send_to_infty (OnePoint.some (0:ℂ))
  let f := e.symm ∘ (OnePoint.some : ℂ → Y)
  let g := e.symm ∘ h ∘ (OnePoint.some : ℂ → Y)
  refine ⟨f,g,e.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe,
    e.symm.isOpenEmbedding.comp (h.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe),?_⟩
  apply eq_univ_of_forall
  intro x
  by_cases hx : e x = ∞
  · exact Or.inr ⟨0,e.symm_apply_eq.mpr (hz.trans hx.symm)⟩
  obtain ⟨z,he⟩ := OnePoint.ne_infty_iff_exists.mp hx
  exact Or.inl ⟨z,e.symm_apply_eq.mpr he⟩

theorem recognition_iff_two_planes : ClosedRecognition ↔
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
      [CompactSpace M] [SimplyConnectedSpace M], TwoPlanes M := by
  constructor
  · intro h M t a c k s
    exact two_of_sphere (h M).some
  · intro h M t a c k s
    obtain ⟨_,_,ef,eg,cov⟩ := h M
    exact sphere_of_two_charts ef eg cov

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]

theorem Cut.model_two_planes (D : Cut S) (x : D.caps.Space)
    (c : CompactSpace (pathComponent x)) (h : TwoPlanes (pathComponent x)) :
    Cut.PlaneOrSphere (pathComponent x) := by
  have := D.caps.hausdorff
  let := D.componentChartedSpace x
  obtain ⟨_,_,ef,eg,cov⟩ := h
  exact Or.inr (sphere_of_two_charts ef eg cov)

omit [ChartedSpace Plane S] in
theorem Cut.model_by_exhaustion [SecondCountableTopology S] (D : Cut S)
    (x : D.caps.Space) {E : Type} [TopologicalSpace E] [T2Space E] [ChartedSpace Plane E]
    [PathConnectedSpace E] {p : E → pathComponent x}
    (cov : IsCoveringMap p) (onto : Surjective p)
    (engulf : ∀ K : Set E, IsCompact K → ∃ f : ℂ → E, IsOpenEmbedding f ∧ K ⊆ range f) :
    Cut.PlaneOrSphere (pathComponent x) := by
  have := D.component_secondCountable x
  have := cover_secondCountable cov
  exact model_of_planar_cover cov onto (Brown.plane engulf)

theorem transverse_planar [ConnectedSpace S] {j : S → Y} (hj : IsOpenEmbedding j)
    {π : ℂ → S} (cov : IsCoveringMap π) (surj : Surjective π)
    {f g : ℝ → S} (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (cross : CrossesLocally (range f) (range g)) (essential : ¬ BoundsDisk (range g)) :
    CurveIsotopic ∅ (range f) (range g) :=
  transverse_isotopy cov surj hf hg free essential (Cut.planar_bicollar hj hg.circle)
    cross (fun _ hu h _ d => (planar_annulus hj hu hg h d essential).1)
end Surface.Epstein
end
