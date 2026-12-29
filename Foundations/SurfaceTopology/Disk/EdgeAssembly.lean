/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.SkeletonFaces
public import TeichmullerSpace.RelTransport

@[expose] public section
open Set Function Surface Topology Filter
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S] {P Q : Set S}

omit [T2Space S] in
/-- Compact-open control of finitely many compact edge pieces in their
open corridors. This does not require uniform coordinates on the surface. -/
theorem finite_corridor_neighborhood {ι : Type} [Finite ι]
    (B O : ι → Set S) (cp : ∀ i, IsCompact (B i))
    (op : ∀ i, IsOpen (O i)) (sub : ∀ i, B i ⊆ O i) :
    ∀ᶠ h : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ i, MapsTo h (B i) (O i) := by
  exact eventually_all.mpr fun i => ContinuousMap.eventually_mapsTo (cp i) (op i) (sub i)

omit [T2Space S] in
/-- Finite assembly of supported edge corrections. B is the part of each
edge to be fixed, A its support. Already fixed pieces and images of
uncorrected pieces must lie outside the other supports. Q is a set of
anchors (including any fixed vertices), also outside the supports.
The individual corrections are assumed constructed; only their
composition and relative isotopy are proved here. -/
theorem finite_supported_edge_correction {ι : Type} [Finite ι]
    (B A : ι → Set S) (h : S ≃ₜ S)
    (hm : ∀ x ∈ P, h x = x)
    (sep : ∀ i j, i ≠ j → Disjoint (A i) (B j))
    (sepImage : ∀ i j, i ≠ j → Disjoint (A i) (h '' B j))
    (anchor : ∀ i, Disjoint (A i) (h '' Q))
    (localCorrection : ∀ i, ∃ u : S ≃ₜ S,
      SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap u.toContinuousMap P ∧
      (∀ x ∈ B i, u (h x) = x) ∧ (∀ x ∈ P, u x = x) ∧
      ∀ x ∉ A i, u x = x) :
    ∃ k : S ≃ₜ S, SurfaceIsotopicRel h.toContinuousMap k.toContinuousMap P ∧
      (∀ x ∈ P, k x = x) ∧ (∀ i x, x ∈ B i → k x = x) ∧
      ∀ x ∈ Q, k x = h x := by
  classical
  let := Fintype.ofFinite ι
  choose u iso key marks away using localCorrection
  have build (F : Finset ι) : ∃ k : S ≃ₜ S,
      SurfaceIsotopicRel h.toContinuousMap k.toContinuousMap P ∧
      (∀ x ∈ P, k x = x) ∧
      (∀ i ∈ F, ∀ x ∈ B i, k x = x) ∧
      (∀ j ∉ F, ∀ x ∈ B j, k x = h x) ∧
      ∀ x ∈ Q, k x = h x := by
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨h,⟨ContinuousMap.HomotopyRel.refl _ _,fun _ => h.isHomeomorph⟩,
        hm,by simp,by simp,fun _ _ => rfl⟩
    | @insert i F ni ih =>
      obtain ⟨k,ki,km,done,rest,anc⟩ := ih
      let v := k.trans (u i)
      have maps : MapsTo k P P := fun x hx => (km x hx).symm ▸ hx
      have vi : SurfaceIsotopicRel k.toContinuousMap v.toContinuousMap P :=
        (iso i).precomposeHomeo k maps
      refine ⟨v,ki.trans vi,?_,?_,?_,?_⟩
      · intro x hx
        change u i (k x) = x
        rw [km x hx,marks i x hx]
      · intro j hj x hx
        change u i (k x) = x
        rcases Finset.mem_insert.mp hj with rfl|hj
        · rw [rest _ ni x hx,key _ x hx]
        · rw [done j hj x hx]
          exact away i x (fun hx' => disjoint_left.mp (sep i j (fun eq => ni (eq.symm ▸ hj))) hx' hx)
      · intro j hj x hx
        change u i (k x) = h x
        rw [rest j (fun m => hj (Finset.mem_insert_of_mem m)) x hx]
        exact away i (h x) (fun hx' => disjoint_left.mp
          (sepImage i j (fun eq => hj (eq ▸ Finset.mem_insert_self i F))) hx' (mem_image_of_mem h hx))
      · intro x hx
        change u i (k x) = h x
        rw [anc x hx]
        exact away i (h x) (fun hx' => disjoint_left.mp (anchor i) hx' (mem_image_of_mem h hx))
  obtain ⟨k,ki,km,done,_,anc⟩ := build Finset.univ
  exact ⟨k,ki,km,fun i => done i (Finset.mem_univ _),anc⟩

/-- A disk-local edge extension, fixing the boundary and avoiding the
marks, induces the ambient correction by the existing Alexander trick.
The supports in the finite assembly may be taken to be the interiors,
rather than the closed disks. -/
theorem IsotopyCell.extend_edge_correction (D : IsotopyCell S)
    (avoid : Disjoint D.A P) (h : S ≃ₜ S) (B : Set S)
    (inc : MapsTo h B D.A)
    (f : UnitDisk ≃ₜ UnitDisk)
    (fix : ∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z)
    (correct : ∀ x (hx : x ∈ B), (D.e (f (D.e.symm ⟨h x,inc hx⟩))).val = x) :
    ∃ u : S ≃ₜ S,
      SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap u.toContinuousMap P ∧
      (∀ x ∈ B, u (h x) = x) ∧ (∀ x ∈ P, u x = x) ∧
      ∀ x ∉ interior D.A, u x = x := by
  obtain ⟨u,iso,key,away⟩ := disk_supported_isotopy D.e avoid
    (fun z => (D.boundary z).mp) f fix
  refine ⟨u,iso,?_,?_,?_⟩
  · intro x hx
    have eq := key (D.e.symm ⟨h x,inc hx⟩)
    rw [D.e.apply_symm_apply] at eq
    exact eq.trans (correct x hx)
  · intro x hx
    exact away x (fun m => disjoint_left.mp avoid m hx)
  · intro x hx
    by_cases m : x ∈ D.A
    · let z := D.e.symm ⟨x,m⟩
      have eq : D.e z = ⟨x,m⟩ := D.e.apply_symm_apply _
      have bd : ‖z.val‖ = 1 := (D.boundary z).mp (by rw [eq]; exact ⟨subset_closure m,hx⟩)
      have k := key z
      rw [fix z bd,eq] at k
      exact k
    · exact away x m

/-- Complete the face step after simultaneous disk-local edge
extensions. The remaining geometric input is explicitly the existence
of those extensions with separated interior supports, and the fixing
of the portions of the skeleton outside the chosen edge pieces
(for example in vertex neighborhoods). -/
theorem isotopic_of_finite_edge_extensions {ι κ : Type} [Finite ι] [Finite κ]
    (D : ι → IsotopyCell S) (E : κ → IsotopyCell S) (B : κ → Set S)
    (h : S ≃ₜ S)
    (cover : ∀ x : S, ∃ i, x ∈ (D i).A)
    (overlap : ∀ i j, i ≠ j →
      (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A)
    (cellmark : ∀ i (x : (D i).A), x.val ∈ P →
      x.val ∈ frontier (D i).A ∨ (D i).e.symm x = diskCenter)
    (hm : ∀ x ∈ P, h x = x)
    (anchors : ∀ i, h ((D i).e diskCenter).val ∈ interior (D i).A)
    (V : Set S) (vf : ∀ x ∈ V, h x = x)
    (skel : ∀ i, frontier (D i).A ⊆ V ∪ ⋃ j, B j)
    (avoid : ∀ j, Disjoint (E j).A P)
    (sep : ∀ i j, i ≠ j → Disjoint (interior (E i).A) (B j))
    (sepImage : ∀ i j, i ≠ j → Disjoint (interior (E i).A) (h '' B j))
    (safe : ∀ j, Disjoint (interior (E j).A)
      (h '' (V ∪ range (fun i => ((D i).e diskCenter).val))))
    (inc : ∀ j, MapsTo h (B j) (E j).A)
    (extensions : ∀ j, ∃ f : UnitDisk ≃ₜ UnitDisk,
      (∀ z : UnitDisk, ‖z.val‖ = 1 → f z = z) ∧
      ∀ x (hx : x ∈ B j), ((E j).e (f ((E j).e.symm ⟨h x,inc j hx⟩))).val = x) :
    SurfaceIsotopicRel h.toContinuousMap (Homeomorph.refl S).toContinuousMap P := by
  choose f ff fc using extensions
  obtain ⟨k,iso,km,edges,keep⟩ := finite_supported_edge_correction B
    (fun j => interior (E j).A) h hm sep sepImage safe
    (fun j => (E j).extend_edge_correction (avoid j) h (B j) (inc j) (f j) (ff j) (fc j))
  have fix : ∀ i x, x ∈ frontier (D i).A → k x = x := by
    intro i x hx
    rcases skel i hx with hv|he
    · exact (keep x (Or.inl hv)).trans (vf x hv)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp he
      exact edges j x hj
  have ka (i : ι) : k ((D i).e diskCenter).val ∈ interior (D i).A := by
    rw [keep _ (Or.inr (mem_range_self i))]
    exact anchors i
  obtain ⟨H,hH⟩ := isotopic_of_fixed_cellular_skeleton D k cover overlap fix ka km cellmark
  exact iso.trans ⟨H.symm,fun t => hH (unitInterval.symm t)⟩

end Surface.Disk
end
