/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinConclusion
public import Foundations.SurfaceTopology.Epstein.EpsteinEnd
public import Foundations.SurfaceTopology.Epstein.EpsteinTwoCharts
public import Foundations.SurfaceTopology.Epstein.EpsteinRecognition

@[expose] public section
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  [ConnectedSpace S] [CompactSpace S]

/-- Take a small coordinate disk and test its exterior for a nonseparating circle. -/
theorem nonseparating_of_not_sphere (n : ¬ Nonempty (S ≃ₜ OnePoint ℂ)) :
    ∃ T : Set S, Jordan T ∧ IsConnected Tᶜ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨D,d,_,_⟩ := round_basis (show (univ : Set S) ∈ 𝓝 x from univ_mem)
  obtain ⟨f,ef,sub⟩ := d.chart
  have r := d.region.exterior
  have nd : ¬ IsDiskRegion (closure D)ᶜ := by
    intro disk
    obtain ⟨g,eg,rg⟩ := r.chart_of_disk disk
    refine n (sphere_of_two_charts ef eg ?_)
    rw [rg]
    exact eq_univ_of_forall fun y => by
      by_cases h : y ∈ closure D
      · exact Or.inl (sub h)
      exact Or.inr h
  obtain ⟨T,j,m,c⟩ := r.nonseparating isClosed_closure.isCompact nd
  obtain ⟨y,hy⟩ := r.extc.nonempty
  exact ⟨T,j,⟨⟨y,fun k => hy (m k)⟩,c⟩⟩

theorem closed_recognition : ClosedRecognition := by
  intro M t h a k s
  by_contra n
  obtain ⟨T,j,c⟩ := nonseparating_of_not_sphere n
  exact jordan_separates j j.sides c.isPreconnected

end Surface.Epstein
end

