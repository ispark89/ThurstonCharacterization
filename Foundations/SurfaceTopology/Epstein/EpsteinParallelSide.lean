/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinRectangle
public import Foundations.SurfaceTopology.Epstein.EpsteinRectangleSide

@[expose] public section
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

/-- A deck transformation reversing the period carries the lifted
line to the same side as its inverse. -/
theorem reversal_same_side {S : Type} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace Plane S] [OrientedSurface S]
    {p : ℂ → S} (cov : IsCoveringMap p) {u : ℝ → ℂ} (hu : IsClosedEmbedding u)
    (d r : ℂ ≃ₜ ℂ) (od : ∀ z, p (d z) = p z) (or' : ∀ z, p (r z) = p z)
    (step : ∀ t, d (u t) = u (t+1)) (back : ∀ t, d (r (u t)) = r (u (t-1)))
    (off : Disjoint (range u) (range (r ∘ u))) :
    ∃ K : Set ℂ, IsPreconnected K ∧ Disjoint K (range u) ∧
      range (r ∘ u) ⊆ K ∧ range (r.symm ∘ u) ⊆ K := by
  obtain ⟨j,a,b,N,_,hj,n,j1,j2,e1,e2,_⟩ := exists_rectangle hu d r step back off
    (disjoint_translate cov d od u hu step)
  exact rectangle_side cov hu d r od or' step back off hj n j1 j2 e1 e2

end Surface.Epstein
end

