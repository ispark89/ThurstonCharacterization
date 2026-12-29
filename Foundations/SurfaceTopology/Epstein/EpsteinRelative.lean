/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinMarked
public import Foundations.SurfaceTopology.Epstein.EpsteinFiniteTrack
public import Foundations.SurfaceTopology.Epstein.EpsteinExtendTrack
public import Foundations.SurfaceTopology.Epstein.EpsteinTrivial

@[expose] public section
open Surface.Bigon
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

theorem BoundsDisk.rel_empty {S : Type} [TopologicalSpace S] {A : Set S}
    (d : BoundsDisk A) : BoundsDiskRel ∅ A := by
  obtain ⟨k,i,e⟩ := d
  exact ⟨k,i,e,disjoint_empty _⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace Plane S] [OrientedSurface S] {f g : ℝ → S} {P : Set S}

/-- Compact support for the ambient isotopy of essential curves. -/
theorem baer_epstein_compact [ConnectedSpace S] (hf : Simple f) (hg : Simple g)
    (free : Free ∅ f g) (n : ¬ BoundsDisk (range g)) :
    ∃ K : Set S, IsCompact K ∧ range f ⊆ K ∧ range g ⊆ K ∧
      CurveIsotopic Kᶜ (range f) (range g) :=
  compact_upgrade hf hg (oriented_bicollar hg) n (baer_epstein hf hg free n)

/-- For images of simple closed curves we may include the disk case.
There is no prescribed parametrization of the final image. -/
theorem baer_epstein_all [ConnectedSpace S] (hf : Simple f) (hg : Simple g)
    (free : Free ∅ f g) : CompactIsotopic (range f) (range g) := by
  by_cases d : BoundsDisk (range g)
  · have z : Free ∅ g (fun _ => g 0) :=
      free_iff.mpr (Or.inl ((d.rel_empty).contract hg))
    have h := free.trans z hg.period (fun _ => rfl)
    have null : Move ∅ f (fun _ => g 0) := (free_iff.mp h).elim id id
    exact (theorem_1_7 hf null).compact_isotopic d
  obtain ⟨K,k,_,_,i⟩ := baer_epstein_compact hf hg free d
  exact ⟨K,k,i⟩

/-- Work on the component of the complement containing the homotopy.
Both the curves and the support stay away from every mark. -/
theorem baer_epstein_rel_compact (cl : IsClosed P) (hf : Simple f) (hg : Simple g)
    (free : Free P f g) :
    ∃ K : Set S, IsCompact K ∧ Disjoint K P ∧ CurveIsotopic Kᶜ (range f) (range g) := by
  obtain ⟨U,op,conn,sub,u,v,hu,hv,hom,rfl,rfl⟩ := free_restriction cl hf hg free
  let := restricted_charts op
  let := restricted_oriented op
  let := isConnected_iff_connectedSpace.mp conn
  obtain ⟨K,k,iso⟩ := baer_epstein_all hu hv hom
  rw [range_comp,range_comp]
  refine ⟨_,k.image continuous_subtypeVal,?_,extend_curve_supported op k iso⟩
  apply disjoint_left.mpr
  rintro _ ⟨x,_,rfl⟩
  exact sub x.property

theorem baer_epstein_rel (cl : IsClosed P) (hf : Simple f) (hg : Simple g)
    (free : Free P f g) : CurveIsotopic P (range f) (range g) := by
  obtain ⟨K,_,off,h,i,e⟩ := baer_epstein_rel_compact cl hf hg free
  exact ⟨h,i.mono (fun _ hx => disjoint_right.mp off hx),e⟩

theorem free_iff_isotopic_rel (cl : IsClosed P) (hf : Simple f) (hg : Simple g)
    (df : Disjoint (range f) P) : Free P f g ↔ CurveIsotopic P (range f) (range g) :=
  ⟨baer_epstein_rel cl hf hg, of_iso hf hg (fun t => disjoint_left.mp df (mem_range_self t))⟩

end Surface.Epstein
end

