/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinTopological
public import Foundations.SurfaceTopology.Epstein.EpsteinOrientSign
public import Foundations.SurfaceTopology.Epstein.EpsteinInternal

@[expose] public section
open Surface.Annulus Surface.Bigon
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace Plane S] [OrientedSurface S] {f g : ℝ → S} {U C : Set S}

/-- The Jordan formulation has no parametrization in its conclusion. -/
theorem Jordan.bicollar (j : Jordan C) : Bicollar C := by
  have h := oriented_bicollar (walk_simple j.some.symm)
  rwa [walk_range] at h

/-- Epstein's annulus lemma with both boundary images specified. -/
theorem _root_.Surface.Annulus.exact_annulus (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (dis : Disjoint (range f) (range g)) (n : ¬ BoundsDisk (range g)) : Cut.Exact f g :=
  annulus_of_disjoint hf hg free (bicollar_of_disjoint hf hg free dis) dis n

variable [ConnectedSpace S]

/-- A compact side with one boundary circle which is not a disk
contains a two-sided nonseparating circle in its interior. -/
theorem Region.nonseparating_circle (r : Region U) (k : IsCompact (closure U))
    (n : ¬ IsDiskRegion U) :
    ∃ T : Set S, Jordan T ∧ NonseparatingIn (closure U) T := by
  obtain ⟨T,j,m,c⟩ := r.internal_nonseparating_auto k n
  exact ⟨T,j,by rwa [r.reg],j.bicollar,c⟩

/-- Baer–Epstein for essential unoriented simple closed curves.
No chosen covering, bicollar or general position is required. -/
theorem baer_epstein (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (n : ¬ BoundsDisk (range g)) : CurveIsotopic ∅ (range f) (range g) :=
  baer_of_bicollars hf hg free (oriented_bicollar hf) (oriented_bicollar hg) n

theorem free_iff_isotopic (hf : Simple f) (hg : Simple g) (n : ¬ BoundsDisk (range g)) :
    Free ∅ f g ↔ CurveIsotopic ∅ (range f) (range g) :=
  ⟨fun h => baer_epstein hf hg h n, of_iso hf hg (fun _ => notMem_empty _)⟩

end Surface.Epstein
end

open Surface.Epstein
#print axioms baer_epstein
#print axioms Region.nonseparating_circle
#print axioms Surface.Annulus.exact_annulus
#print axioms closed_recognition
#print axioms noncompact_plane

