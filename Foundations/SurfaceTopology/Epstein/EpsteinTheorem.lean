/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinCircle
public import Foundations.SurfaceTopology.Epstein.EpsteinInversion
public import Foundations.SurfaceTopology.Epstein.EpsteinCorollaries

/-! # Ambient isotopy of parametrized simple closed curves

Topological, orientable version of Epstein's Theorem 2.1. The terminal
homeomorphism is specified on every parameter of the first embedding.
The relative version keeps the support off a closed set of marks. -/
@[expose] public section
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S]

section
variable [SecondCountableTopology S] [ChartedSpace Plane S] [OrientedSurface S]
  {P : Set S} {f g : ℝ → S}

/-- Epstein 2.1 on the complement of a closed set. -/
theorem theorem_2_1_rel (cl : IsClosed P) (hf : Simple f) (hg : Simple g)
    (mv : Move P f g) (n : ¬ BoundsDiskRel P (range f)) :
    ∃ K : Set S, IsCompact K ∧ Disjoint K P ∧ ∃ a : S ≃ₜ S,
      SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap a.toContinuousMap Kᶜ ∧
      ∀ t, a (f t) = g t := by
  obtain ⟨U,op,conn,sub,u,v,hu,hv,m,rfl,rfl⟩ := move_restriction cl hf hg mv
  let := restricted_charts op
  let := restricted_oriented op
  let := isConnected_iff_connectedSpace.mp conn
  have nd : ¬ BoundsDisk (range u) := by
    intro d
    apply n
    rw [range_comp]
    exact d.rel sub
  obtain ⟨K,k,h,i,r⟩ := match_parameter hu hv m (no_inversion hu nd)
  obtain ⟨a,ia,e⟩ := extend_open_isotopy op k i
  refine ⟨_,k.image continuous_subtypeVal,?_,a,ia,fun t =>
    (e (u t)).trans (congrArg Subtype.val (r t))⟩
  apply disjoint_left.mpr
  rintro _ ⟨x,_,rfl⟩
  exact sub x.property

/-- The period-one formulation, with exact terminal parametrization. -/
theorem baer_epstein_parametrized (hf : Simple f) (hg : Simple g)
    (mv : Move ∅ f g) (n : ¬ BoundsDisk (range f)) :
    ∃ K : Set S, IsCompact K ∧ ∃ a : S ≃ₜ S,
      SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap a.toContinuousMap Kᶜ ∧
      ∀ t, a (f t) = g t := by
  have nd : ¬ BoundsDiskRel ∅ (range f) := by
    rintro ⟨k,i,e,_⟩
    exact n ⟨k,i,e⟩
  obtain ⟨K,k,_,h⟩ := theorem_2_1_rel isClosed_empty hf hg mv nd
  exact ⟨K,k,h⟩

/-- Epstein, Theorem 2.1 for circle embeddings in orientable surfaces
without boundary. The isotopy is topological and compactly supported. -/
theorem theorem_2_1 {f g : C(Circle,S)} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (h : f.Homotopic g) (n : ¬ BoundsDisk (range f)) :
    ∃ K : Set S, IsCompact K ∧ ∃ a : S ≃ₜ S,
      SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap a.toContinuousMap Kᶜ ∧
      ∀ z : Circle, a (f z) = g z := by
  obtain ⟨K,k,a,i,e⟩ := baer_epstein_parametrized (circle_simple hf) (circle_simple hg)
    (circle_move h) (by rwa [circle_trace])
  refine ⟨K,k,a,i,fun z => ?_⟩
  obtain ⟨t,rfl⟩ := turn_onto z
  exact e t

end

/-- If the given homotopy lies in an open surface, extend the isotopy
to the ambient space, with support in a compact subset of that surface.
In particular the open set may be the interior of a surface with boundary. -/
theorem theorem_2_1_open {U : Set S} [SecondCountableTopology U] [ChartedSpace Plane U]
    [OrientedSurface U] (op : IsOpen U) {f g : C(Circle,U)}
    (hf : IsEmbedding f) (hg : IsEmbedding g) (h : f.Homotopic g)
    (n : ¬ BoundsDisk (range f)) :
    ∃ K : Set S, IsCompact K ∧ K ⊆ U ∧ ∃ a : S ≃ₜ S,
      SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap a.toContinuousMap Kᶜ ∧
      ∀ z : Circle, a (f z).val = (g z).val := by
  obtain ⟨K,k,b,i,r⟩ := theorem_2_1 hf hg h n
  obtain ⟨a,ia,e⟩ := extend_open_isotopy op k i
  refine ⟨_,k.image continuous_subtypeVal,?_,a,ia,fun z =>
    (e _).trans (congrArg Subtype.val (r z))⟩
  rintro _ ⟨x,_,rfl⟩
  exact x.property

end Surface.Epstein
end

