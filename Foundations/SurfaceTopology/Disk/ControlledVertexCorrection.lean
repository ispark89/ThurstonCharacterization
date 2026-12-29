/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.VertexNeighborhoodCorrection

@[expose] public section
open Set Function Metric Topology Filter Surface
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace Plane S] {P V Q : Set S}

omit [ChartedSpace Plane S] in
/-- The union of finitely many pairwise disjoint closed disks has
those disks as its connected components. Here only the forward
containment for a preconnected subset meeting a specified disk is
required. -/
theorem preconnected_subset_disjoint_cells {ι : Type} [Finite ι]
    (D : ι → IsotopyCell S) (dis : ∀ i j, i ≠ j → Disjoint (D i).A (D j).A)
    {Z : Set S} (zc : IsPreconnected Z) (sub : Z ⊆ ⋃ j, (D j).A)
    (i : ι) (hit : (Z ∩ (D i).A).Nonempty) : Z ⊆ (D i).A := by
  classical
  let B := ⋃ j : {j : ι // j ≠ i}, (D j.val).A
  have bc : IsClosed B := isClosed_iUnion_of_finite fun j => (D j.val).closed
  have bd : Disjoint (D i).A B := disjoint_left.mpr fun x hx hy => by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (dis i j.val j.property.symm) hx hj
  obtain ⟨U,W,uo,wo,du,bw,uw⟩ := normal_separation (D i).closed bc bd
  have ab : Z ⊆ (D i).A ∪ B := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (sub hx)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
  have zu : Z ⊆ U := zc.subset_left_of_subset_union uo wo uw
    (ab.trans (union_subset_union du bw)) (hit.mono (inter_subset_inter_right _ du))
  intro x hx
  exact (ab hx).resolve_right (fun h => disjoint_left.mp uw (zu hx) (bw h))

omit [ChartedSpace Plane S] in
/-- Retain the exact support information in the vertex correction:
at each point the image is unchanged, or both the original and
the corrected images belong to the SAME outer vertex disk.
No size bound on the annular extension is assumed. -/
theorem finite_vertex_neighborhood_correction_localized {ι : Type} [Finite ι]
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
        (∀ x ∈ Q, k x = h x) ∧
        ∀ x, k x = h x ∨ ∃ i, h x ∈ (outer i).A ∧ k x ∈ (outer i).A := by
  have all := eventually_all.mpr fun i =>
    vertex_inverse_extension_eventually (outer i) (inner i) (sub i) (cin i)
  have safe : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ i, MapsTo g Q ((outer i).A)ᶜ :=
    eventually_all.mpr fun i => ContinuousMap.eventually_mapsTo qcl.isCompact
      (outer i).closed.isOpen_compl (fun _ hx hy => disjoint_left.mp (qd i) hy hx)
  filter_upwards [all,safe] with g ge gs h he hp
  subst g
  choose inc f ff fix using fun i => ge i h rfl
  let A := ⋃ i, (outer i).A
  let Q' := Q ∪ h ⁻¹' Aᶜ
  have safe' (i : ι) : Disjoint (outer i).A (h '' Q') := by
    refine disjoint_left.mpr ?_
    rintro x hx ⟨y,hy,rfl⟩
    rcases hy with hy|hy
    · exact gs i hy hx
    · exact hy (mem_iUnion.mpr ⟨i,hx⟩)
  obtain ⟨k,iso,km,kfix,kq⟩ := finite_vertex_neighborhood_correction_of_extensions
    outer inner h hp dis (fun i => (sub i).trans interior_subset)
    (fun i => interior_subset (cin i)) marks
    (fun i x hx => interior_subset (inc i hx)) safe'
    (fun i => ⟨f i,ff i,fix i⟩)
  let v := h.symm.trans k
  have vf (y : S) (hy : y ∉ A) : v y = y := by
    have m : h.symm y ∈ Q' := Or.inr (by change h (h.symm y) ∉ A; rwa [h.apply_symm_apply])
    exact (kq (h.symm y) m).trans (h.apply_symm_apply _)
  have va : MapsTo v A A := by
    intro y hy
    by_contra hy'
    have e : v y = y := v.injective (vf _ hy')
    exact hy' (e.symm ▸ hy)
  have vp (i : ι) : MapsTo v (outer i).A (outer i).A := by
    have hc : IsPreconnected (outer i).A := by
      have e : range (fun z : UnitDisk => ((outer i).e z).val) = (outer i).A := by
        ext x
        exact ⟨by rintro ⟨z,rfl⟩; exact ((outer i).e z).property,
          fun hx => by obtain ⟨z,hz⟩ := (outer i).e.surjective ⟨x,hx⟩; exact ⟨z,congrArg Subtype.val hz⟩⟩
      have : ConnectedSpace UnitDisk := isConnected_iff_connectedSpace.mp (Metric.isConnected_closedBall (by norm_num : (0:ℝ) ≤ 1))
      rw [← e]
      exact (isConnected_range (continuous_subtypeVal.comp (outer i).e.continuous)).isPreconnected
    have hi : IsPreconnected (v '' (outer i).A) := hc.image _ v.continuous.continuousOn
    have subA : v '' (outer i).A ⊆ A :=
      (mapsTo_iff_image_subset.mp va).trans' (image_mono (fun _ hx => mem_iUnion.mpr ⟨i,hx⟩))
    let p := ((outer i).e diskCenter).val
    have pm : p ∈ (inner i).A := interior_subset (cin i)
    have hp' : h p ∈ (outer i).A := interior_subset (inc i pm)
    have vv : v (h p) = p := by change k (h.symm (h p)) = p; rw [h.symm_apply_apply,kfix i p pm]
    exact mapsTo_iff_image_subset.mpr (preconnected_subset_disjoint_cells outer dis hi subA i
      ⟨p,⟨h p,hp',vv⟩,interior_subset (sub i pm)⟩)
  refine ⟨k,iso,km,kfix,fun x hx => kq x (Or.inl hx),?_⟩
  intro x
  by_cases hx : h x ∈ A
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact Or.inr ⟨i,hi,by simpa [v] using vp i hi⟩
  · exact Or.inl (by simpa [v] using vf (h x) hx)

omit [ChartedSpace Plane S] in
/-- For fixed outer disks, control the corrected homeomorphism on any
finite list of compact-open tests, provided each outer support is
contained in the test's open target or avoids its compact source.
Unlike closeness of the original map alone, this support condition
also controls the arbitrary annular extension. -/
theorem finite_vertex_correction_under_tests {ι J : Type} [Finite ι] [Finite J]
    (outer inner : ι → IsotopyCell S)
    (dis : ∀ i j, i ≠ j → Disjoint (outer i).A (outer j).A)
    (sub : ∀ i, (inner i).A ⊆ interior (outer i).A)
    (cin : ∀ i, ((outer i).e diskCenter).val ∈ interior (inner i).A)
    (marks : ∀ i (z : (outer i).A), z.val ∈ P → (outer i).e.symm z = diskCenter)
    (qcl : IsClosed Q) (qd : ∀ i, Disjoint (outer i).A Q)
    (B U : J → Set S) (bc : ∀ j, IsCompact (B j)) (uo : ∀ j, IsOpen (U j))
    (bu : ∀ j, B j ⊆ U j)
    (guard : ∀ i j, (outer i).A ⊆ U j ∨ Disjoint (outer i).A (B j)) :
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g → (∀ x ∈ P, h x = x) →
      ∃ k : S ≃ₜ S, SurfaceIsotopicRel h.toContinuousMap k.toContinuousMap P ∧
        (∀ x ∈ P, k x = x) ∧ (∀ i x, x ∈ (inner i).A → k x = x) ∧
        (∀ x ∈ Q, k x = h x) ∧ ∀ j, MapsTo k (B j) (U j) := by
  have ev := finite_vertex_neighborhood_correction_localized outer inner dis sub cin marks qcl qd
  have evU : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ j, MapsTo g (B j) (U j) := eventually_all.mpr fun j =>
    ContinuousMap.eventually_mapsTo (bc j) (uo j) (bu j)
  have evguard : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ i j, (outer i).A ⊆ U j ∨ MapsTo g (B j) ((outer i).A)ᶜ := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    rcases guard i j with sub|d
    · exact Filter.Eventually.of_forall fun _ => Or.inl sub
    · exact (ContinuousMap.eventually_mapsTo (f := (Homeomorph.refl S).toContinuousMap)
        (bc j) (outer i).closed.isOpen_compl (fun _ hx hy => disjoint_left.mp d hy hx)).mono
          fun _ h => Or.inr h
  filter_upwards [ev,evU,evguard] with g ge gu gg h he hp
  subst g
  obtain ⟨k,iso,km,kf,kq,kctrl⟩ := ge h rfl hp
  refine ⟨k,iso,km,kf,kq,fun j x hx => ?_⟩
  rcases kctrl x with eq|⟨i,hi,hk⟩
  · exact eq.symm ▸ gu j hx
  · rcases gg i j with sub|avoid
    · exact sub hk
    · exact (avoid hx hi).elim

/-- Arbitrarily prescribed compact-open control is possible at the
vertex stage by choosing the nested vertex disks subordinate to the
finitely many compact-open tests. The inner disks in this theorem are
chosen AFTER the prescribed neighborhood. -/
theorem nested_vertex_correction_controlled (fin : P.Finite) (fv : V.Finite)
    (qcl : IsClosed Q) (vq : Disjoint V Q)
    (N : Set C(S,S)) (nh : N ∈ 𝓝 (Homeomorph.refl S).toContinuousMap) :
    ∃ inner : V → IsotopyCell S, (∀ i, i.val ∈ interior (inner i).A) ∧
      (∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
        ∀ h : S ≃ₜ S, h.toContinuousMap = g → (∀ x ∈ P, h x = x) →
        ∃ k : S ≃ₜ S, SurfaceIsotopicRel h.toContinuousMap k.toContinuousMap P ∧
          (∀ x ∈ P, k x = x) ∧ (∀ i x, x ∈ (inner i).A → k x = x) ∧
          (∀ x ∈ Q, k x = h x) ∧ k.toContinuousMap ∈ N) := by
  classical
  obtain ⟨T,tf,ht,tn⟩ := ContinuousMap.mem_nhds_iff.mp nh
  let := tf.fintype
  let := fv.fintype
  let B (j : T) := j.val.1
  let U (j : T) := j.val.2
  have bc (j : T) : IsCompact (B j) := (ht _ _ j.property).1
  have uo (j : T) : IsOpen (U j) := (ht _ _ j.property).2.1
  have bu (j : T) : B j ⊆ U j := (ht _ _ j.property).2.2
  obtain ⟨W,hW,dis⟩ := fv.t2_separation
  let L (i : V) (j : T) := if i.val ∈ B j then U j else (B j)ᶜ
  let O (i : V) := (W i.val \ Q) ∩ ⋂ j, L i j
  have lo (i : V) (j : T) : IsOpen (L i j) := by
    dsimp [L]
    split_ifs
    · exact uo j
    · exact (bc j).isClosed.isOpen_compl
  have lm (i : V) (j : T) : i.val ∈ L i j := by
    dsimp [L]
    split_ifs with h
    · exact bu j h
    · exact h
  have oo (i : V) : IsOpen (O i) :=
    ((hW _).2.sdiff qcl).inter (isOpen_iInter_of_finite (lo i))
  have om (i : V) : i.val ∈ O i := ⟨⟨(hW _).1,fun h => disjoint_left.mp vq i.property h⟩,
    mem_iInter.mpr (lm i)⟩
  choose outer oi os marks center using fun i => marked_cell_basis fin (oo i) (om i)
  choose inner ii isub _ _ using fun i => marked_cell_basis fin isOpen_interior (oi i)
  have od (i j : V) (ne : i ≠ j) : Disjoint (outer i).A (outer j).A :=
    (dis i.property j.property (fun h => ne (Subtype.ext h))).mono
      (fun _ hx => (os i hx).1.1) (fun _ hx => (os j hx).1.1)
  have oq (i : V) : Disjoint (outer i).A Q := disjoint_left.mpr fun x hx hq => (os i hx).1.2 hq
  have guard (i : V) (j : T) : (outer i).A ⊆ U j ∨ Disjoint (outer i).A (B j) := by
    have subL : (outer i).A ⊆ L i j := fun x hx => mem_iInter.mp (os i hx).2 j
    by_cases h : i.val ∈ B j
    · exact Or.inl (by simpa [L,h] using subL)
    · exact Or.inr (disjoint_left.mpr fun x hx hb => (show x ∉ B j from by simpa [L,h] using subL hx) hb)
  refine ⟨inner,ii,?_⟩
  have ev := finite_vertex_correction_under_tests outer inner od isub
    (fun i => (center i).symm ▸ ii i) marks qcl oq B U bc uo bu guard
  filter_upwards [ev] with g ge h he hp
  obtain ⟨k,ki,km,kf,kq,kt⟩ := ge h he hp
  exact ⟨k,ki,km,kf,kq,tn (fun A C hac => kt ⟨(A,C),hac⟩)⟩


end Surface.Disk
end
