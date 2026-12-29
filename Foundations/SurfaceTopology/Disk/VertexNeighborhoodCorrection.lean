/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.VertexNeighborhoods
public import Foundations.SurfaceTopology.Disk.VertexOrientation

@[expose] public section
open Set Function Metric Topology Filter Surface
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace Plane S] {P V Q : Set S}

omit [ChartedSpace Plane S] in
/-- On a compact-open neighborhood of the identity, simultaneous
vertex-neighborhood correction needs no extension hypothesis.
All marks and all protected anchors are preserved as in the finite
assembly theorem. -/
theorem finite_vertex_neighborhood_correction {ι : Type} [Finite ι]
    (outer inner : ι → IsotopyCell S)
    (dis : ∀ i j, i ≠ j → Disjoint (outer i).A (outer j).A)
    (sub : ∀ i, (inner i).A ⊆ interior (outer i).A)
    (cin : ∀ i, ((outer i).e diskCenter).val ∈ interior (inner i).A)
    (marks : ∀ i (z : (outer i).A), z.val ∈ P → (outer i).e.symm z = diskCenter)
    (qcl : IsClosed Q) (qd : ∀ i, Disjoint (outer i).A Q) :
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g → (∀ x ∈ P, h x = x) →
      ∃ k : S ≃ₜ S, SurfaceIsotopicRel h.toContinuousMap k.toContinuousMap P ∧
        (∀ x ∈ P, k x = x) ∧ (∀ i x, x ∈ (inner i).A → k x = x) ∧
        ∀ x ∈ Q, k x = h x := by
  have all := eventually_all.mpr fun i =>
    vertex_inverse_extension_eventually (outer i) (inner i) (sub i) (cin i)
  have safe : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ i, MapsTo g Q ((outer i).A)ᶜ :=
    eventually_all.mpr fun i => ContinuousMap.eventually_mapsTo qcl.isCompact
      (outer i).closed.isOpen_compl (fun _ hx hy => disjoint_left.mp (qd i) hy hx)
  filter_upwards [all,safe] with g ge gs h he hp
  subst g
  choose inc f ff fix using fun i => ge i h rfl
  exact finite_vertex_neighborhood_correction_of_extensions outer inner h hp dis
    (fun i => (sub i).trans interior_subset) (fun i => interior_subset (cin i)) marks
    (fun i x hx => interior_subset (inc i hx))
    (fun i => disjoint_left.mpr fun x hx ⟨y,hy,ey⟩ => gs i hy (ey.symm ▸ hx))
    (fun i => ⟨f i,ff i,fix i⟩)

/-- Realize all the prescribed vertex neighborhoods simultaneously,
using pairwise disjoint nested disks chosen by the marked-cell basis. -/
theorem nested_vertex_correction (fin : P.Finite) (fv : V.Finite)
    (qcl : IsClosed Q) (vq : Disjoint V Q) :
    ∃ inner : V → IsotopyCell S, (∀ i, i.val ∈ interior (inner i).A) ∧
      (∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
        ∀ h : S ≃ₜ S, h.toContinuousMap = g → (∀ x ∈ P, h x = x) →
        ∃ k : S ≃ₜ S, SurfaceIsotopicRel h.toContinuousMap k.toContinuousMap P ∧
          (∀ x ∈ P, k x = x) ∧ (∀ i x, x ∈ (inner i).A → k x = x) ∧
          ∀ x ∈ Q, k x = h x) := by
  obtain ⟨outer,inner,dis,qd,inc,center,marks,_⟩ := nested_vertex_disks fin fv qcl vq
  let := fv.fintype
  refine ⟨inner,fun i => (inc i).1,?_⟩
  exact finite_vertex_neighborhood_correction outer inner dis (fun i => (inc i).2)
    (fun i => (center i).symm ▸ (inc i).1) marks qcl qd

end Surface.Disk
end
