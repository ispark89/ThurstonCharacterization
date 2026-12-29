/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.GeometryBase
public import Foundations.RiemannSurfaces.GenusZero
public import Foundations.TeichmullerSpaces.Deformation.ModuliAtlas
public import Foundations.Quasiconformal.Beltrami.BeltramiConnected

@[expose] public section
open Teichmuller.Deformation
/-! # The normalized sphere atlas -/
open Surface Thurston Set
open scoped Manifold
open Thurston.Sphere
open scoped ContDiff Thurston.Sphere
namespace Surface
variable {S : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ConnectedSpace S] [ChartedSpace Plane S] [OrientedSurface S] [CompactSpace S]

/-- Compact-open topology on positive homeomorphisms to the sphere. -/
@[instance_reducible] noncomputable def markingTopology (S : Type) [TopologicalSpace S] [ChartedSpace Plane S] :
    TopologicalSpace (SphereMarking S) :=
  TopologicalSpace.induced (fun a : SphereMarking S => a.val.toContinuousMap) inferInstance

omit [CompactSpace S] in
/-- Uniformization supplies the round representative needed for the
marked-sphere description of the Teichmüller topology. -/
theorem sphere_markings_surjective (P : Set S) (sphere : Nonempty (S ≃ₜ Y)) :
    Function.Surjective (fun a : SphereMarking S => TeichmullerSpace.mk (a.property.marked P)) := by
  intro x
  obtain ⟨M,rfl⟩ := Quotient.exists_rep (s := TeichSetoid S P) x
  obtain ⟨a,ha,e⟩ := (uniformizable_iff M).mp (uniformizable_of_sphere sphere M)
  exact ⟨⟨a,ha⟩,e.symm⟩

set_option linter.unusedVariables false in
/-- The positions of
the remaining punctures after three-point normalization give a local
homeomorphism. For fewer than three points the model is zero-dimensional.
Connectedness and continuity on locally path connected parameter spaces
are proved separately, not assumed here. -/
theorem _root_.Teichmuller.normalized_moduli_local_homeomorphism {P : Set S} (fin : P.Finite)
    (sphere : Nonempty (S ≃ₜ Y))
    (onto : Function.Surjective
      (fun a : SphereMarking S => TeichmullerSpace.mk (a.property.marked P))) :
    letI := Surface.FiniteType.metric fin (Or.inl sphere)
    ∃ z : TeichmullerSpace S P → Surface.FiniteType.Model 0 P, IsLocalHomeomorph z ∧
      (3 ≤ P.ncard → ∃ o : Teichmuller.Deformation.LabelOrder P, ∀ x, ∃ A, o.Presents A x (z x)) :=
  moduli_exists fin sphere

namespace FiniteType

/-- Normalized charts have identity transitions. This gives their
analyticity without choosing solutions of a Beltrami equation. -/
theorem marked_sphere_atlas {P : Set S} (fin : P.Finite) (sphere : Nonempty (S ≃ₜ Y)) :
    letI := metric fin (Or.inl sphere)
    ∃ A : ChartedSpace (Model 0 P) (TeichmullerSpace S P),
      letI := A
      IsManifold 𝓘(ℂ,Model 0 P) ω (TeichmullerSpace S P) ∧ Preferred 0 fin (Or.inl sphere) A := by
  let := metric fin (Or.inl sphere)
  obtain ⟨z,hz,rep⟩ := (Teichmuller.normalized_moduli_local_homeomorphism fin sphere
    (sphere_markings_surjective P sphere))
  choose c mem eq using (show ∀ x, ∃ c : OpenPartialHomeomorph (TeichmullerSpace S P)
    (Model 0 P), x ∈ c.source ∧ z = ⇑c from hz)
  let A : ChartedSpace (Model 0 P) (TeichmullerSpace S P) :=
    ⟨range c,c,mem,fun x => mem_range_self x⟩
  have hA : Preferred 0 fin (Or.inl sphere) A := by
    intro _ hp
    obtain ⟨o,ho⟩ := rep hp
    refine ⟨o.a,o.b,o.c,o.l,o.ab,o.bc,o.ac,o.rest,?_⟩
    intro x y _
    obtain ⟨B,e,ma,mb,mc,ml⟩ := ho y
    exact ⟨B.a,B.pos,e,ma,mb,mc,fun i => (ml i).trans
      (congrArg (fun f : TeichmullerSpace S P → Model 0 P => ((f y i : ℂ) : Y)) (eq x))⟩
  exact ⟨selectedCharts A,sphere_atlas_of_preferred A hA⟩

end FiniteType

/-- The choice of normalized charts is independent of the proof of existence. -/
@[instance_reducible] noncomputable def teichAtlas (F : ThurstonMap S) :
    letI := teichMetric F
    ChartedSpace (LabelSpace F) (TeichmullerSpace S F.P) :=
  letI := F.sphere.some.symm.compactSpace
  (Surface.FiniteType.marked_sphere_atlas F.pcf F.sphere).choose

omit [CompactSpace S] in
theorem teichAnalytic (F : ThurstonMap S) :
    letI := teichMetric F
    letI := teichAtlas F
    IsManifold 𝓘(ℂ, LabelSpace F) ω (TeichmullerSpace S F.P) :=
  letI := F.sphere.some.symm.compactSpace
  (Surface.FiniteType.marked_sphere_atlas F.pcf F.sphere).choose_spec.1

omit [CompactSpace S] in
theorem normalized_charts (F : ThurstonMap S) : NormalizedAtlas F (teichAtlas F) :=
  letI := F.sphere.some.symm.compactSpace
  (Surface.FiniteType.marked_sphere_atlas F.pcf F.sphere).choose_spec.2 rfl

omit [CompactSpace S] in
/-- The standard low-complexity fact from the proof of Corollary 2.4. -/
theorem three_points_rigid (F : ThurstonMap S) (h : F.P.ncard ≤ 3) :
    Subsingleton (TeichmullerSpace S F.P) := by
  let := F.sphere.some.symm.compactSpace
  let := teichMetric F
  let := teichAtlas F
  obtain ⟨a,ha⟩ := External.positive_marking inferInstance F.sphere
  let : ConnectedSpace (TeichmullerSpace S F.P) := Beltrami.sphere_connected F.pcf ⟨a,ha⟩
  have dim : Subsingleton (LabelSpace F) := by
    unfold LabelSpace
    rw [Nat.sub_eq_zero_of_le h]
    infer_instance
  let : DiscreteTopology (TeichmullerSpace S F.P) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    let c := chartAt (LabelSpace F) x
    have hx : x ∈ c.source := mem_chart_source _ _
    have eq : c.source = {x} := by
      ext y
      rw [mem_singleton_iff]
      exact ⟨fun hy => c.injOn hy hx (dim.elim _ _),fun e => e.symm ▸ hx⟩
    rw [← eq]
    exact c.open_source
  exact subsingleton_of_preconnected_totallyDisconnected

end Surface
