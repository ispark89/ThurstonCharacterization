/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.IncidentSkeleton
public import Foundations.SurfaceTopology.Disk.EdgeCorridors

@[expose] public section
open Set Function Metric Topology Filter Surface
open scoped unitInterval
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]

/-- A closed, truncated edge excludes both endpoint vertices. -/
def edgeCore {x y : S} (a : Path x y) (δ : ℝ) : Set S :=
  a '' {t : I | δ ≤ t.val ∧ t.val ≤ 1-δ}

omit [T2Space S] [CompactSpace S] in
theorem edgeCore_compact {x y : S} (a : Path x y) (δ : ℝ) :
    IsCompact (edgeCore a δ) :=
  ((isClosed_le continuous_const continuous_subtypeVal).inter
    (isClosed_le continuous_subtypeVal continuous_const)).isCompact.image a.continuous

variable {G : Set S} (K : IncidentSkeleton G)

omit [T2Space S] [CompactSpace S] in
theorem IncidentSkeleton.core_avoids_vertices (i : K.κ) {δ : ℝ} (dp : 0 < δ) :
    Disjoint (edgeCore (K.a i) δ) K.V := by
  refine disjoint_left.mpr ?_
  rintro z ⟨t,ht,rfl⟩ hv
  have e := K.vertex_intersection i ⟨hv,mem_range_self t⟩
  rcases e with e|e
  · have eq : t = 0 := K.inj i (e.trans (K.a i).source.symm)
    subst t
    exact dp.not_ge ht.1
  · have eq : t = 1 := K.inj i ((mem_singleton_iff.mp e).trans (K.a i).target.symm)
    subst t
    have : (1 : ℝ) ≤ 1-δ := ht.2
    linarith

omit [T2Space S] [CompactSpace S] in
theorem IncidentSkeleton.core_avoids_other_edge (i j : K.κ) (ne : i ≠ j)
    {δ : ℝ} (dp : 0 < δ) : Disjoint (edgeCore (K.a i) δ) (range (K.a j)) := by
  refine disjoint_left.mpr ?_
  intro z hz hj
  have hi : z ∈ range (K.a i) := by obtain ⟨t,_,rfl⟩ := hz; exact mem_range_self t
  have he := (K.incidence i j ne ⟨hi,hj⟩).1
  have hv : z ∈ K.V := by
    rcases he with he|he
    · exact he.symm ▸ (K.endpoints i).1
    · exact (mem_singleton_iff.mp he).symm ▸ (K.endpoints i).2
  exact disjoint_left.mp (K.core_avoids_vertices i dp) hz hv

/-- Disjoint compact central edge pieces have pairwise disjoint open
corridors, avoiding all other whole edges, all vertices, and any
prescribed closed protected set disjoint from the pieces. -/
theorem IncidentSkeleton.separated_edge_corridors (δ : K.κ → ℝ)
    (dp : ∀ i, 0 < δ i) (Q : Set S) (qc : IsClosed Q)
    (qd : ∀ i, Disjoint (edgeCore (K.a i) (δ i)) Q) :
    ∃ U : K.κ → Set S, (∀ i, IsOpen (U i)) ∧
      (∀ i, edgeCore (K.a i) (δ i) ⊆ U i) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ i, Disjoint (U i) (K.V ∪ Q)) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (range (K.a j))) ∧
      (∀ᶠ f : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
        ∀ i, MapsTo f (edgeCore (K.a i) (δ i)) (U i)) := by
  classical
  let := K.finiteκ
  let B i := edgeCore (K.a i) (δ i)
  let F (i : K.κ) := (K.V ∪ Q) ∪ ⋃ j : {j : K.κ // j ≠ i}, range (K.a j.val)
  have fc (i : K.κ) : IsClosed (F i) := by
    apply (K.finiteV.isClosed.union qc).union
    exact isClosed_iUnion_of_finite fun j => (isCompact_range (K.a j.val).continuous).isClosed
  have fd (i : K.κ) : Disjoint (B i) (F i) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    rcases hz' with (hv|hq)|hj
    · exact disjoint_left.mp (K.core_avoids_vertices i (dp i)) hz hv
    · exact disjoint_left.mp (qd i) hz hq
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hj
      exact disjoint_left.mp (K.core_avoids_other_edge i j.val (Ne.symm j.property) (dp i)) hz hj
  have h (i : K.κ) := normal_separation (edgeCore_compact (K.a i) (δ i)).isClosed (fc i) (fd i)
  choose O W oo wo bo fw dis using h
  have co (i : K.κ) : Disjoint (closure (O i)) (F i) :=
    ((dis i).closure_left (wo i)).mono_right (fw i)
  let U (i : K.κ) := O i \ ⋃ j : {j : K.κ // j ≠ i}, closure (O j.val)
  have uo (i : K.κ) : IsOpen (U i) :=
    (oo i).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have bu (i : K.κ) : B i ⊆ U i := by
    intro z hz
    refine ⟨bo i hz,?_⟩
    intro hh
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    have hF : z ∈ F j.val := Or.inr (mem_iUnion.mpr
      ⟨⟨i,Ne.symm j.property⟩,by obtain ⟨t,_,rfl⟩ := hz; exact mem_range_self t⟩)
    exact disjoint_left.mp (co j.val) hj hF
  refine ⟨U,uo,bu,?_,?_,?_,finite_corridor_neighborhood B U
    (fun i => edgeCore_compact (K.a i) (δ i)) uo bu⟩
  · intro i j ne
    exact disjoint_left.mpr fun z hz hj =>
      hz.2 (mem_iUnion.mpr ⟨⟨j,Ne.symm ne⟩,subset_closure hj.1⟩)
  · intro i
    exact (co i).mono (fun _ hz => subset_closure hz.1) subset_union_left
  · intro i j ne
    exact (co i).mono (fun _ hz => subset_closure hz.1)
      (fun _ hz => Or.inr (mem_iUnion.mpr ⟨⟨j,Ne.symm ne⟩,hz⟩))

end Surface.Disk
end
