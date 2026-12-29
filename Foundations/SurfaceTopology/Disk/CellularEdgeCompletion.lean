/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.CoreCrosscutCorrection

@[expose] public section
open Set Function Metric Topology Filter Surface
open scoped unitInterval
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace Plane S] {P : Set S}

/-- Complete the cellular relative isotopy once a sufficiently
close map fixes vertex points and slightly enlarged edge end pieces.
All edge corridors, compact-open separation requirements, and the
face anchor conditions are supplied by the cellular data. -/
theorem cellular_edge_completion {ι : Type} [Finite ι]
    (D : ι → IsotopyCell S)
    (cover : ∀ x : S, ∃ i, x ∈ (D i).A)
    (overlap : ∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A)
    (cellmark : ∀ i (z : (D i).A), z.val ∈ P →
      z.val ∈ frontier (D i).A ∨ (D i).e.symm z = diskCenter)
    (fin : P.Finite)
    (K : IncidentSkeleton (⋃ i, frontier (D i).A))
    (markV : P ∩ (⋃ i, frontier (D i).A) ⊆ K.V)
    (strip : K.HasEdgeStrips) (δ η : K.κ → ℝ)
    (dp : ∀ i, 0 < δ i) (dl : ∀ i, δ i < 1/2) (ep : ∀ i, 0 < η i) :
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g →
      (∀ x ∈ P, h x = x) → (∀ x ∈ K.V, h x = x) →
      (∀ i x, x ∈ edgeEndPieces (K.a i) (δ i+η i) → h x = x) →
      SurfaceIsotopicRel h.toContinuousMap (Homeomorph.refl S).toContinuousMap P := by
  classical
  let := K.finiteκ
  let B i := edgeCore (K.a i) (δ i)
  let c (i : ι) := ((D i).e diskCenter).val
  have cin (i : ι) : c i ∈ interior (D i).A := (D i).interior_iff _ |>.mpr (by norm_num [diskCenter])
  let Q := P ∪ range c
  have qc : IsClosed Q := (fin.union (finite_range c)).isClosed
  have sk (j : K.κ) : range (K.a j) ⊆ ⋃ i, frontier (D i).A :=
    fun x hx => K.cover.symm ▸ Or.inr (mem_iUnion.mpr ⟨j,hx⟩)
  have cd (i : ι) : c i ∉ ⋃ j, frontier (D j).A := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases eq : i = j
    · exact hj.2 (eq ▸ cin i)
    · exact (overlap i j eq ⟨interior_subset (cin i),(D j).closed.closure_subset hj.1⟩).1.2 (cin i)
  have qd (i : K.κ) : Disjoint (B i) Q := by
    refine disjoint_left.mpr ?_
    intro x hx hq
    have he : x ∈ range (K.a i) := by obtain ⟨t,_,rfl⟩ := hx; exact mem_range_self _
    rcases hq with hp|⟨j,rfl⟩
    · exact disjoint_left.mp (K.core_avoids_vertices i (dp i)) hx (markV ⟨hp,sk i he⟩)
    · exact cd j (sk i he)
  obtain ⟨E,ed,eq,eo,core,inter,ends,trace⟩ := K.separated_crosscut_disks δ dp dl Q qc qd strip
  let V0 := K.V ∪ ⋃ j, edgeEndPieces (K.a j) (δ j)
  have vd (i : K.κ) : Disjoint (interior (E i).A) V0 := by
    refine disjoint_left.mpr ?_
    intro x hx hv
    rcases hv with hv|hv
    · exact disjoint_left.mp (eq i) (interior_subset hx) (Or.inl hv)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hv
      obtain ⟨t,ht,rfl⟩ := hj
      by_cases ne : i = j
      · subst j
        have m : K.a i t ∈ edgeCore (K.a i) (δ i) := by
          rw [← trace i]; exact ⟨interior_subset hx,mem_range_self _⟩
        obtain ⟨s,hs,e⟩ := m
        have st : s = t := K.inj i e
        subst s
        have a : t.val = δ i ∨ t.val = 1-δ i := by
          rcases ht with ht|ht
          · exact Or.inl (le_antisymm ht hs.1)
          · exact Or.inr (le_antisymm hs.2 ht)
        exact (ends i t a).2 hx
      · exact disjoint_left.mp (eo i j ne) (interior_subset hx) (mem_range_self _)
  have skel (i : ι) : frontier (D i).A ⊆ V0 ∪ ⋃ j, B j := by
    intro x hx
    have m := K.cover ▸ (mem_iUnion.mpr ⟨i,hx⟩ : x ∈ ⋃ j, frontier (D j).A)
    rcases m with m|m
    · exact Or.inl (Or.inl m)
    · obtain ⟨j,t,rfl⟩ := mem_iUnion.mp m
      by_cases hj : t.val ≤ δ j ∨ 1-δ j ≤ t.val
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,t,hj,rfl⟩))
      · push Not at hj
        exact Or.inr (mem_iUnion.mpr ⟨j,t,⟨hj.1.le,hj.2.le⟩,rfl⟩)
  have ex := eventually_all.mpr fun i =>
    core_crosscut_extension_eventually (K.a i) (K.inj i) (E i) (dp i) (dl i) (ep i) (inter i) (ends i)
  have aev : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ i, g (c i) ∈ interior (D i).A := eventually_all.mpr fun i =>
    (ContinuousMap.eventually_mapsTo (f := (Homeomorph.refl S).toContinuousMap)
      (isCompact_singleton (x := c i)) isOpen_interior
      (fun _ hx => (mem_singleton_iff.mp hx).symm ▸ cin i)).mono
      fun _ h => h (mem_singleton _)
  have cev : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ j, MapsTo g (range c) ((E j).A)ᶜ := eventually_all.mpr fun j =>
    ContinuousMap.eventually_mapsTo (finite_range c).isCompact (E j).closed.isOpen_compl
      (fun _ hx hy => disjoint_left.mp (eq j) hy (Or.inr (Or.inr hx)))
  have sev : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ i j, i ≠ j → MapsTo g (B j) ((E i).A)ᶜ := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases ne : i = j
    · subst j; exact Eventually.of_forall (fun _ h => (h rfl).elim)
    · exact (ContinuousMap.eventually_mapsTo (f := (Homeomorph.refl S).toContinuousMap)
        (edgeCore_compact (K.a j) (δ j)) (E i).closed.isOpen_compl
        (fun _ hx hy => disjoint_left.mp (ed i j ne) hy (core j hx))).mono fun _ h _ => h
  filter_upwards [ex,aev,cev,sev] with g ge ga gc gs h he hp hv hefix
  subst g
  have vf : ∀ x ∈ V0, h x = x := by
    intro x hx
    rcases hx with hx|hx
    · exact hv x hx
    · obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hx
      apply hefix j
      refine ⟨t,?_,rfl⟩
      rcases ht with ht|ht
      · exact Or.inl (by linarith [ep j])
      · exact Or.inr (by linarith [ep j])
  choose inc f ff fix using fun i => ge i h rfl (hefix i)
  refine isotopic_of_finite_edge_extensions D E B h cover overlap cellmark hp ga
    V0 vf skel (fun i => (eq i).mono_right (fun _ hx => Or.inr (Or.inl hx)))
    (fun i j ne => (ed i j ne).mono interior_subset (core j)) ?_ ?_ inc
    (fun i => ⟨f i,ff i,fix i⟩)
  · intro i j ne
    refine disjoint_left.mpr ?_
    rintro x hx ⟨y,hy,ey⟩
    exact gs i j ne hy (ey.symm ▸ interior_subset hx)
  · intro i
    refine disjoint_left.mpr ?_
    rintro x hx ⟨y,hy,rfl⟩
    rcases hy with hy|hy
    · exact disjoint_left.mp (vd i) (vf y hy ▸ hx) hy
    · exact gc i hy (interior_subset hx)

end Surface.Disk
end
