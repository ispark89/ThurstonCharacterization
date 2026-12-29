/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinPosition
public import Foundations.SurfaceTopology.Epstein.EpsteinParallelDeck
public import Foundations.SurfaceTopology.Epstein.EpsteinComponentCollar

/-! # Baer–Epstein for topologically embedded two-sided circles -/
@[expose] public section
open Surface.Annulus Surface.Bigon
open Set Function Surface Thurston Topology
noncomputable section
namespace Surface.Epstein
open Surface.Curves

/-- Freely homotopic bicollared circles are ambient isotopic as
unoriented subsets. The essentiality assumption excludes circles bounding
a disk. Neither general position nor a model of the universal cover is
part of the input. -/
theorem baer_of_bicollars {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    [T2Space S] [SecondCountableTopology S] [ChartedSpace Plane S] [OrientedSurface S]
    {f g : ℝ → S} (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (bf : Bicollar (range f)) (bg : Bicollar (range g)) (n : ¬ BoundsDisk (range g)) :
    CurveIsotopic ∅ (range f) (range g) := by
  by_cases eq : range f = range g
  · rw [eq]
    exact CurveIsotopic.refl _ _
  obtain ⟨A,iso,cross⟩ := transverse_position bf hg.circle eq
  let e := (CurveIsotopic.jordan_circle iso hf.circle).some.symm
  have hu := walk_simple e
  have h : range (walk e) = A := walk_range e
  rw [← h] at iso cross
  have hom := free.surface_change_curves hf hg hu hg iso (CurveIsotopic.refl _ _)
  have bu : Bicollar (range (walk e)) := by
    obtain ⟨j,_,hj⟩ := iso
    rw [← hj]
    exact bf.map_injective j.continuous j.injective
  exact CurveIsotopic.trans iso (transverse_surface hu hg hom bu bg cross n)

end Surface.Epstein
end

