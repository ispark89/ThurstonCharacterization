/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.CyclicSectors
public import Foundations.SurfaceTopology.Disk.ThinCollar
public import Foundations.SurfaceTopology.Disk.CyclicPartition

@[expose] public section
open Set Function Topology Filter Surface Surface.Annulus
open scoped unitInterval
noncomputable section
namespace Surface.Disk
variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- The boundary graph is the union of the two rims and all the seams. -/
def _root_.Surface.Annulus.AnnularMesh.graph {ι : Type} {C D : Set S} (M : AnnularMesh ι C D) : Set S :=
  C ∪ D ∪ ⋃ i, range (M.seam i)

omit [T2Space S] in
theorem _root_.Surface.Annulus.AnnularMesh.edges_subset_graph {ι : Type} {C D : Set S}
    (M : AnnularMesh ι C D) (i : ι) : M.edges i ⊆ M.graph := by
  rintro z ((m|m)|m|m)
  · exact Or.inr (mem_iUnion.mpr ⟨i,m⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨M.next i,m⟩)
  · exact Or.inl (Or.inl ((M.ac i).subset (Or.inl m)))
  · exact Or.inl (Or.inr ((M.bc i).subset (Or.inl m)))

/-- The actual graph correspondence: the inner rim follows the prescribed
homeomorphism, the outer rim is fixed, and each seam follows its parameter. -/
def meshCorrespondence {ι : Type} {C C' D : Set S}
    (M : AnnularMesh ι C D) (N : AnnularMesh ι C' D) (h : S ≃ₜ S) (x y : S) : Prop :=
  (x ∈ C ∧ y = h x) ∨ (x ∈ D ∧ y = x) ∨
    ∃ i t, x = M.seam i t ∧ y = N.seam i t

omit [T2Space S] in
theorem meshCorrespondence_functional {ι : Type} {C C' D : Set S}
    (M : AnnularMesh ι C D) (N : AnnularMesh ι C' D) (h : S ≃ₜ S)
    (apart : Disjoint C D) (inner : ∀ i, N.x i = h (M.x i))
    (outer : N.y = M.y)
    {x y z : S} (xy : meshCorrespondence M N h x y) (xz : meshCorrespondence M N h x z) : y = z := by
  have onC (i : ι) (t : I) (m : M.seam i t ∈ C) : N.seam i t = h (M.seam i t) := by
    have eq : M.seam i t = M.x i := (M.sc i).subset ⟨mem_range_self t,m⟩
    rw [M.si i (eq.trans (M.seam i).source.symm),(N.seam i).source,(M.seam i).source,inner]
  have onD (i : ι) (t : I) (m : M.seam i t ∈ D) : N.seam i t = M.seam i t := by
    have eq : M.seam i t = M.y i := (M.sd i).subset ⟨mem_range_self t,m⟩
    rw [M.si i (eq.trans (M.seam i).target.symm),(N.seam i).target,(M.seam i).target,outer]
  rcases xy with ⟨xc,rfl⟩|⟨xd,rfl⟩|⟨i,t,eq,rfl⟩ <;>
    rcases xz with ⟨xc',rfl⟩|⟨xd',rfl⟩|⟨j,s,eq',rfl⟩
  · rfl
  · exact (disjoint_left.mp apart xc xd').elim
  · rw [eq']; exact (onC j s (eq' ▸ xc)).symm
  · exact (disjoint_left.mp apart xc' xd).elim
  · rfl
  · rw [eq']; exact (onD j s (eq' ▸ xd)).symm
  · rw [eq]; exact onC i t (eq ▸ xc')
  · rw [eq]; exact onD i t (eq ▸ xd')
  · by_cases ij : i = j
    · subst j
      rw [M.si i (eq.symm.trans eq')]
    · exact (disjoint_left.mp (M.sep _ _ ij) (show x ∈ range (M.seam i) from ⟨t,eq.symm⟩)
        ⟨s,eq'.symm⟩).elim

omit [T2Space S] in
theorem meshCorrespondence_symm {ι : Type} {C C' D : Set S}
    (M : AnnularMesh ι C D) (N : AnnularMesh ι C' D) (h : S ≃ₜ S)
    (hc : h '' C = C') {x y : S} :
    meshCorrespondence M N h x y ↔ meshCorrespondence N M h.symm y x := by
  constructor
  · rintro (⟨m,rfl⟩|⟨m,rfl⟩|⟨i,t,rfl,rfl⟩)
    · exact Or.inl ⟨hc ▸ mem_image_of_mem h m,(h.symm_apply_apply _).symm⟩
    · exact Or.inr (Or.inl ⟨m,rfl⟩)
    · exact Or.inr (Or.inr ⟨i,t,rfl,rfl⟩)
  · rintro (⟨m,rfl⟩|⟨m,rfl⟩|⟨i,t,rfl,rfl⟩)
    · exact Or.inl ⟨h.injective.mem_set_image.mp (by rwa [h.apply_symm_apply, hc]),(h.apply_symm_apply _).symm⟩
    · exact Or.inr (Or.inl ⟨m,rfl⟩)
    · exact Or.inr (Or.inr ⟨i,t,rfl,rfl⟩)

/-- The matched skeleton map is a single homeomorphism. Thus all face
boundary correspondences automatically agree, in both directions. -/
theorem paired_mesh_graph_homeomorph {ι : Type} [Finite ι] {C C' D : Set S}
    (M : AnnularMesh ι C D) (N : AnnularMesh ι C' D) (h : S ≃ₜ S)
    (cc : IsCompact C) (dc : IsCompact D) (hc : h '' C = C')
    (apart : Disjoint C D) (apart' : Disjoint C' D)
    (inner : ∀ i, N.x i = h (M.x i)) (outer : N.y = M.y) :
    ∃ F : M.graph ≃ₜ N.graph, ∀ x : M.graph, meshCorrespondence M N h x.val (F x).val := by
  classical
  have cc' : IsCompact C' := hc ▸ cc.image h.continuous
  have fwd (x : M.graph) : ∃ y : N.graph, meshCorrespondence M N h x.val y.val := by
    rcases x.property with (m|m)|m
    · exact ⟨⟨h x.val,Or.inl (Or.inl (hc ▸ mem_image_of_mem h m))⟩,Or.inl ⟨m,rfl⟩⟩
    · exact ⟨⟨x.val,Or.inl (Or.inr m)⟩,Or.inr (Or.inl ⟨m,rfl⟩)⟩
    · obtain ⟨i,t,e⟩ := mem_iUnion.mp m
      exact ⟨⟨N.seam i t,Or.inr (mem_iUnion.mpr ⟨i,mem_range_self _⟩)⟩,Or.inr (Or.inr ⟨i,t,e.symm,rfl⟩)⟩
  choose F hF using fwd
  have rev (y : N.graph) : ∃ x : M.graph, meshCorrespondence M N h x.val y.val := by
    rcases y.property with (m|m)|m
    · obtain ⟨x,hx,e⟩ := hc.symm.subset m
      exact ⟨⟨x,Or.inl (Or.inl hx)⟩,Or.inl ⟨hx,e.symm⟩⟩
    · exact ⟨⟨y.val,Or.inl (Or.inr m)⟩,Or.inr (Or.inl ⟨m,rfl⟩)⟩
    · obtain ⟨i,t,e⟩ := mem_iUnion.mp m
      exact ⟨⟨M.seam i t,Or.inr (mem_iUnion.mpr ⟨i,mem_range_self _⟩)⟩,Or.inr (Or.inr ⟨i,t,rfl,e.symm⟩)⟩
  have uniqueF {x y z} := meshCorrespondence_functional M N h apart inner outer (x:=x) (y:=y) (z:=z)
  have uniqueR {x y z} := meshCorrespondence_functional N M h.symm apart'
    (fun i => by rw [inner,h.symm_apply_apply]) outer.symm (x:=x) (y:=y) (z:=z)
  have fi : Injective F := by
    intro x y eq
    apply Subtype.ext
    exact uniqueR ((meshCorrespondence_symm M N h hc).mp (hF x))
      (eq.symm ▸ (meshCorrespondence_symm M N h hc).mp (hF y))
  have fs : Surjective F := by
    intro y
    obtain ⟨x,hx⟩ := rev y
    exact ⟨x,Subtype.ext (uniqueF (hF x) hx)⟩
  have srcCompact : IsCompact M.graph := (cc.union dc).union (isCompact_iUnion fun i => isCompact_range (M.seam i).continuous)
  have dstCompact : IsCompact N.graph := (cc'.union dc).union (isCompact_iUnion fun i => isCompact_range (N.seam i).continuous)
  let : CompactSpace M.graph := isCompact_iff_compactSpace.mp srcCompact
  let : CompactSpace N.graph := isCompact_iff_compactSpace.mp dstCompact
  let A (x : C) : M.graph × N.graph :=
    (⟨x.val,Or.inl (Or.inl x.property)⟩,⟨h x.val,Or.inl (Or.inl (hc ▸ mem_image_of_mem h x.property))⟩)
  let B (x : D) : M.graph × N.graph :=
    (⟨x.val,Or.inl (Or.inr x.property)⟩,⟨x.val,Or.inl (Or.inr x.property)⟩)
  let P (i : ι) (t : I) : M.graph × N.graph :=
    (⟨M.seam i t,Or.inr (mem_iUnion.mpr ⟨i,mem_range_self _⟩)⟩,
      ⟨N.seam i t,Or.inr (mem_iUnion.mpr ⟨i,mem_range_self _⟩)⟩)
  have graph : F.graph = range A ∪ range B ∪ ⋃ i, range (P i) := by
    ext ⟨x,y⟩
    change F x = y ↔ _
    constructor
    · rintro rfl
      rcases hF x with ⟨m,e⟩|⟨m,e⟩|⟨i,t,e,d⟩
      · exact Or.inl (Or.inl ⟨⟨_,m⟩,Prod.ext rfl (Subtype.ext e.symm)⟩)
      · exact Or.inl (Or.inr ⟨⟨_,m⟩,Prod.ext rfl (Subtype.ext e.symm)⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨i,t,Prod.ext (Subtype.ext e.symm) (Subtype.ext d.symm)⟩)
    · rintro ((⟨z,eq⟩|⟨z,eq⟩)|m)
      · rw [show x = (A z).1 from congrArg Prod.fst eq.symm,
          show y = (A z).2 from congrArg Prod.snd eq.symm]
        exact Subtype.ext (uniqueF (hF _) (Or.inl ⟨z.property,rfl⟩))
      · have ex : x = (B z).1 := congrArg Prod.fst eq.symm
        have ey : y = (B z).2 := congrArg Prod.snd eq.symm
        rw [ex,ey]
        exact Subtype.ext (uniqueF (hF _) (Or.inr (Or.inl ⟨z.property,rfl⟩)))
      · obtain ⟨i,t,eq⟩ := mem_iUnion.mp m
        rw [show x = (P i t).1 from congrArg Prod.fst eq.symm,
          show y = (P i t).2 from congrArg Prod.snd eq.symm]
        exact Subtype.ext (uniqueF (hF _) (Or.inr (Or.inr ⟨i,t,rfl,rfl⟩)))
  have cf : Continuous F := by
    apply continuous_of_isClosed_graph
    rw [graph]
    let : CompactSpace C := isCompact_iff_compactSpace.mp cc
    let : CompactSpace D := isCompact_iff_compactSpace.mp dc
    have ca : Continuous A := (continuous_subtypeVal.subtype_mk _).prodMk
      ((h.continuous.comp continuous_subtypeVal).subtype_mk _)
    have cb : Continuous B := (continuous_subtypeVal.subtype_mk _).prodMk (continuous_subtypeVal.subtype_mk _)
    have cp (i : ι) : Continuous (P i) := ((M.seam i).continuous.subtype_mk _).prodMk ((N.seam i).continuous.subtype_mk _)
    exact ((isCompact_range ca).isClosed.union (isCompact_range cb).isClosed).union
      (isClosed_iUnion_of_finite fun i => (isCompact_range (cp i)).isClosed)
  have c : Continuous (Equiv.ofBijective F ⟨fi,fs⟩) := cf
  exact ⟨c.homeoOfEquivCompactToT2,hF⟩

/-- Restrict the common graph homeomorphism to each exact Jordan
boundary. The restrictions preserve all shared vertices and seams. -/
theorem paired_mesh_face_maps {ι : Type} [Finite ι] {C C' D : Set S}
    (M : AnnularMesh ι C D) (N : AnnularMesh ι C' D) (h : S ≃ₜ S)
    (cc : IsCompact C) (dc : IsCompact D) (hc : h '' C = C')
    (apart : Disjoint C D) (apart' : Disjoint C' D)
    (inner : ∀ i, N.x i = h (M.x i)) (outer : N.y = M.y)
    (next : N.next = M.next)
    (ia : ∀ i, h '' range (M.inner i) = range (N.inner i))
    (oa : ∀ i, range (M.outer i) = range (N.outer i)) :
    ∃ F : M.graph ≃ₜ N.graph,
      (∀ x : M.graph, meshCorrespondence M N h x.val (F x).val) ∧
      ∀ i, F '' (Subtype.val ⁻¹' M.edges i) = Subtype.val ⁻¹' N.edges i := by
  obtain ⟨F,hF⟩ := paired_mesh_graph_homeomorph M N h cc dc hc apart apart' inner outer
  have mapped {x : M.graph} {y : S} (r : meshCorrespondence M N h x.val y) :
      (F x).val = y := meshCorrespondence_functional M N h apart inner outer (hF x) r
  have onC (x : M.graph) (hx : x.val ∈ C) : (F x).val = h x.val :=
    mapped (Or.inl ⟨hx,rfl⟩)
  have onD (x : M.graph) (hx : x.val ∈ D) : (F x).val = x.val :=
    mapped (Or.inr (Or.inl ⟨hx,rfl⟩))
  have onS (i : ι) (t : I) (x : M.graph) (hx : x.val = M.seam i t) :
      (F x).val = N.seam i t :=
    mapped (Or.inr (Or.inr ⟨i,t,hx,rfl⟩))
  refine ⟨F,hF,fun i => ?_⟩
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    change x.val ∈ M.edges i at hx
    change (F x).val ∈ N.edges i
    rcases hx with ((⟨t,e⟩|⟨t,e⟩)|m|m)
    · exact Or.inl (Or.inl ⟨t,(onS i t x e.symm).symm⟩)
    · exact Or.inl (Or.inr ⟨t,by rw [next,onS _ _ x e.symm]⟩)
    · exact Or.inr (Or.inl ((onC x ((M.ac i).subset (Or.inl m))).symm ▸
        (ia i ▸ mem_image_of_mem h m)))
    · exact Or.inr (Or.inr ((onD x ((M.bc i).subset (Or.inl m))).symm ▸ (oa i ▸ m)))
  · intro hz
    change z.val ∈ N.edges i at hz
    have lift (y : S) (hy : y ∈ M.edges i) (r : meshCorrespondence M N h y z.val) :
        z ∈ F '' (Subtype.val ⁻¹' M.edges i) :=
      ⟨⟨y,M.edges_subset_graph i hy⟩,hy,Subtype.ext (mapped r)⟩
    rcases hz with ((⟨t,e⟩|⟨t,e⟩)|m|m)
    · exact lift _ (Or.inl (Or.inl (mem_range_self t))) (Or.inr (Or.inr ⟨i,t,rfl,e.symm⟩))
    · exact lift _ (Or.inl (Or.inr (mem_range_self t))) (Or.inr (Or.inr ⟨M.next i,t,rfl,by rw [← next]; exact e.symm⟩))
    · obtain ⟨w,hw,eq⟩ := (ia i).symm.subset m
      exact lift _ (Or.inr (Or.inl hw)) (Or.inl ⟨(M.ac i).subset (Or.inl hw),eq.symm⟩)
    · exact lift _ (Or.inr (Or.inr ((oa i).symm.subset m))) (Or.inr (Or.inl ⟨(N.bc i).subset (Or.inl m),rfl⟩))

/-- Matching cyclic meshes on the two annuli give the complete paired
JordanPartitionBase on the ambient surface. No extra face-incidence or
boundary-gluing hypotheses are needed. -/
theorem paired_mesh_partition [ChartedSpace Plane S] {ι : Type} [Fintype ι] [Nonempty ι]
    (O B : IsotopyCell S) (h : S ≃ₜ S)
    (bs : B.A ⊆ interior O.A) (hs : h '' B.A ⊆ interior O.A)
    (M : AnnularMesh ι (frontier (h '' B.A)) (frontier O.A))
    (N : AnnularMesh ι (frontier B.A) (frontier O.A))
    (sm : ∀ i, range (M.seam i) ⊆ O.A \ interior (h '' B.A))
    (sn : ∀ i, range (N.seam i) ⊆ O.A \ interior B.A)
    (pm : ∀ i t, 0 < t → t < 1 → M.seam i t ∈ interior O.A \ (h '' B.A))
    (pn : ∀ i t, 0 < t → t < 1 → N.seam i t ∈ interior O.A \ B.A)
    (inner : ∀ i, N.x i = h.symm (M.x i)) (outer : N.y = M.y)
    (next : N.next = M.next)
    (ia : ∀ i, h.symm '' range (M.inner i) = range (N.inner i))
    (oa : ∀ i, range (M.outer i) = range (N.outer i)) :
    ∃ J : JordanPartitionBase O B h, ∃ e : ι ≃ {i : J.ι // i ≠ J.core},
      ∀ i, frontier (J.D (e i).val).A = M.edges i ∧
        frontier (J.E (e i).val).A = N.edges i := by
  classical
  let H := B.imageHomeomorph h
  obtain ⟨D,db,dc,dd⟩ := M.surface_cells O H hs sm pm
  obtain ⟨E,eb,ec,ed⟩ := N.surface_cells O B bs sn pn
  have hc : h.symm '' frontier (h '' B.A) = frontier B.A := by
    rw [← h.image_frontier,image_image]
    simp
  have compactM : IsCompact (frontier H.A) :=
    (isCompact_iff_compactSpace.mpr H.e.compactSpace).of_isClosed_subset isClosed_frontier
      (fun _ m => H.closed.closure_subset m.1)
  have compactO : IsCompact (frontier O.A) :=
    (isCompact_iff_compactSpace.mpr O.e.compactSpace).of_isClosed_subset isClosed_frontier
      (fun _ m => O.closed.closure_subset m.1)
  have apartM : Disjoint (frontier H.A) (frontier O.A) :=
    disjoint_left.mpr fun _ a b => b.2 (hs (H.closed.closure_subset a.1))
  have apartN : Disjoint (frontier B.A) (frontier O.A) :=
    disjoint_left.mpr fun _ a b => b.2 (bs (B.closed.closure_subset a.1))
  obtain ⟨F,hF,Faces⟩ := paired_mesh_face_maps M N h.symm compactM compactO hc
    apartM apartN inner outer next ia oa
  let U : Option ι → IsotopyCell S := fun i => i.elim H D
  let V : Option ι → IsotopyCell S := fun i => i.elim B E
  have src : (⋃ i, (U i).A) = O.A := by
    rw [iUnion_option,show (U none).A = H.A from rfl,show (⋃ i, (U (some i)).A) = ⋃ i, (D i).A from rfl,dc]
    exact Subset.antisymm (union_subset (fun _ h => interior_subset (hs h)) sdiff_subset)
      (fun x hx => by by_cases b : x ∈ H.A; exact Or.inl b; exact Or.inr ⟨hx,fun i => b (interior_subset i)⟩)
  have dst : (⋃ i, (V i).A) = O.A := by
    rw [iUnion_option,show (V none).A = B.A from rfl,show (⋃ i, (V (some i)).A) = ⋃ i, (E i).A from rfl,ec]
    exact Subset.antisymm (union_subset (fun _ h => interior_subset (bs h)) sdiff_subset)
      (fun x hx => by by_cases b : x ∈ B.A; exact Or.inl b; exact Or.inr ⟨hx,fun i => b (interior_subset i)⟩)
  have overlap (C : IsotopyCell S) (W : ι → IsotopyCell S)
      (cov : (⋃ i, (W i).A) = O.A \ interior C.A)
      (dis : ∀ i j, i ≠ j → (W i).A ∩ (W j).A ⊆ frontier (W i).A) :
      ∀ i j : Option ι, i ≠ j →
        (i.elim C W).A ∩ (j.elim C W).A ⊆ frontier (i.elim C W).A := by
    have away (i : ι) (x : S) (hx : x ∈ (W i).A) : x ∉ interior C.A :=
      (cov.subset (mem_iUnion.mpr ⟨i,hx⟩)).2
    rintro (_|i) (_|j) ne x hx
    · exact (ne rfl).elim
    · exact ⟨subset_closure hx.1,away j _ hx.2⟩
    · refine ⟨subset_closure hx.1,?_⟩
      intro m
      have a : Disjoint (W i).A (interior C.A) := disjoint_left.mpr (away i)
      exact disjoint_left.mp ((a.mono_left interior_subset).closure_right isOpen_interior) m
        (C.regular.symm ▸ hx.2)
    · exact dis i j (fun e => ne (congrArg some e)) hx
  have ugraph (i : Option ι) : frontier (U i).A ⊆ M.graph := by
    cases i with
    | none => exact subset_union_left.trans subset_union_left
    | some i => exact (db i).subset.trans (M.edges_subset_graph i)
  have vgraph (i : Option ι) : frontier (V i).A ⊆ N.graph := by
    cases i with
    | none => exact subset_union_left.trans subset_union_left
    | some i => exact (eb i).subset.trans (N.edges_subset_graph i)
  have Fcore (x : M.graph) (hx : x.val ∈ frontier H.A) : (F x).val = h.symm x.val :=
    meshCorrespondence_functional M N h.symm apartM inner outer (hF x) (Or.inl ⟨hx,rfl⟩)
  have Frim (x : M.graph) (hx : x.val ∈ frontier O.A) : (F x).val = x.val :=
    meshCorrespondence_functional M N h.symm apartM inner outer (hF x) (Or.inr (Or.inl ⟨hx,rfl⟩))
  have Fimage (i : Option ι) :
      F '' (Subtype.val ⁻¹' frontier (U i).A) = Subtype.val ⁻¹' frontier (V i).A := by
    cases i with
    | none =>
      change F '' (Subtype.val ⁻¹' frontier H.A) = Subtype.val ⁻¹' frontier B.A
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        change (F x).val ∈ frontier B.A
        rw [Fcore x hx,← hc]
        exact mem_image_of_mem h.symm hx
      · intro hz
        obtain ⟨x,hx,eq⟩ := hc.symm.subset hz
        let w : M.graph := ⟨x,ugraph none hx⟩
        exact ⟨w,hx,Subtype.ext ((Fcore w hx).trans eq)⟩
    | some i =>
      change F '' (Subtype.val ⁻¹' frontier (D i).A) = Subtype.val ⁻¹' frontier (E i).A
      rw [db,eb]
      exact Faces i
  let j (i : Option ι) (x : frontier (U i).A) : M.graph :=
    ⟨x.val,ugraph i x.property⟩
  have maps (i : Option ι) (x : frontier (U i).A) :
      (F (j i x)).val ∈ frontier (V i).A :=
    (Fimage i).subset ⟨j i x,x.property,rfl⟩
  let b (i : Option ι) (x : frontier (U i).A) : frontier (V i).A :=
    ⟨(F (j i x)).val,maps i x⟩
  have bc (i : Option ι) : Continuous (b i) :=
    (continuous_subtypeVal.comp (F.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _
  have bij (i : Option ι) : Bijective (b i) := by
    constructor
    · intro x y eq
      have eq' : (F (j i x)).val = (F (j i y)).val := congrArg (fun w : frontier (V i).A => w.val) eq
      have e : j i x = j i y := F.injective (Subtype.ext eq')
      exact Subtype.ext (congrArg (fun z : M.graph => z.val) e)
    · intro y
      let z : N.graph := ⟨y.val,vgraph i y.property⟩
      obtain ⟨x,hx,eq⟩ := (Fimage i).symm.subset (show z.val ∈ frontier (V i).A from y.property)
      refine ⟨⟨x.val,hx⟩,Subtype.ext ?_⟩
      change (F x).val = y.val
      exact congrArg (fun z : N.graph => z.val) eq
  let b' (i : Option ι) : frontier (U i).A ≃ₜ frontier (V i).A :=
    letI : CompactSpace (frontier (U i).A) := (isCompact_iff_compactSpace.mp
      ((isCompact_iff_compactSpace.mpr (U i).e.compactSpace).of_isClosed_subset isClosed_frontier
        (fun _ m => (U i).closed.closure_subset m.1)))
    (show Continuous (Equiv.ofBijective (b i) (bij i)) from bc i).homeoOfEquivCompactToT2
  let J : JordanPartitionBase O B h := {
    ι := Option ι
    fin := inferInstance
    D := U
    E := V
    src := src
    dst := dst
    sd := overlap H D dc dd
    se := overlap B E ec ed
    b := b'
    matchB := fun i j' x y => by
      change x.val = y.val ↔ (F (j i x)).val = (F (j j' y)).val
      exact ⟨fun e => congrArg (fun z : M.graph => (F z).val) (Subtype.ext e),
        fun e => congrArg Subtype.val (F.injective (Subtype.ext e))⟩
    core := none
    inner := rfl
    target := rfl
    coreMap := fun x => Fcore (j none x) x.property
    rim := fun i x hx ho => by
      refine ⟨subset_closure hx,?_⟩
      exact fun m => ho.2 (interior_mono (fun _ a => src ▸ mem_iUnion.mpr ⟨i,a⟩) m)
    fixed := fun i x hx => Frim (j i x) hx }
  let e : ι ≃ {i : J.ι // i ≠ J.core} := {
    toFun := fun i => ⟨some i,by simp [J]⟩
    invFun := fun x => x.val.getD (Classical.choice inferInstance)
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨(_|i),hi⟩
      · exact (hi rfl).elim
      · rfl }
  exact ⟨J,e,fun i => ⟨db i,eb i⟩⟩

/-- A finite angular mesh, with its windows chosen before the moving
homeomorphism, is the only remaining geometric input. The four exact
edges of a source sector consist of the moved inner arc and the seams
and outer arc in the same window. -/
def AngularMeshInput [CompactSpace S] (L B O : IsotopyCell S)
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A)) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
  ∀ (l u : I) (C E : IsotopyCell S),
    l < collarMid → collarMid < u → u.val-l.val ≤ r →
    C.A ⊆ interior B.A → B.A ⊆ interior E.A → E.A ⊆ interior O.A →
    frontier C.A = annulusLevel a l → frontier E.A = annulusLevel a u →
    (∀ z s, (a (z,s)).val ∈ C.A ↔ s ≤ l) →
    (∀ z s, (a (z,s)).val ∈ E.A ↔ s ≤ u) →
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (T K : ι → Set Circle),
      (∀ i, IsCompact (T i)) ∧ (∀ i, IsOpen (K i)) ∧ (∀ i, T i ⊆ K i) ∧
      (∀ i z, z ∈ K i → ∀ w ∈ K i, dist z w ≤ r) ∧
      ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
        ∀ h : S ≃ₜ S, h.toContinuousMap = g →
        C.A ⊆ interior (h '' B.A) → h '' B.A ⊆ interior E.A →
        ∃ (M : AnnularMesh ι (frontier (h '' B.A)) (frontier E.A))
          (N : AnnularMesh ι (frontier B.A) (frontier E.A)),
          (∀ i, range (M.seam i) ⊆ E.A \ interior (h '' B.A)) ∧
          (∀ i, range (N.seam i) ⊆ E.A \ interior B.A) ∧
          (∀ i t, 0 < t → t < 1 → M.seam i t ∈ interior E.A \ (h '' B.A)) ∧
          (∀ i t, 0 < t → t < 1 → N.seam i t ∈ interior E.A \ B.A) ∧
          (∀ i, N.x i = h.symm (M.x i)) ∧ N.y = M.y ∧ N.next = M.next ∧
          (∀ i, h.symm '' range (M.inner i) = range (N.inner i)) ∧
          (∀ i, range (M.outer i) = range (N.outer i)) ∧
          (∀ i, M.edges i ⊆ (h '' ((fun w : Circle => (a (w,collarMid)).val) '' T i)) ∪
            ((fun z : Circle × I => (a z).val) '' (K i ×ˢ univ))) ∧
          (∀ i, N.edges i ⊆ (fun z : Circle × I => (a z).val) '' (K i ×ˢ univ))

/-- From the small angular meshes to the exact hypothesis of the
existing thin-collar relative-isotopy theorem. All Jordan filling,
boundary correspondence, and angular control steps are discharged. -/
theorem narrow_boundaries_of_angular_meshes [CompactSpace S] [ChartedSpace Plane S]
    (L B O : IsotopyCell S) (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (input : AngularMeshInput L B O a) : NarrowBoundaryPartitions L B O a := by
  intro r rp rl l u C E lm mu wid cb be eo cf ef cm em
  obtain ⟨ι,fi,ne,T,K,tc,ko,sub,diam,ev⟩ := input r rp rl l u C E lm mu wid cb be eo cf ef cm em
  let : Fintype ι := fi
  let : Nonempty ι := ne
  filter_upwards [ev,angular_control_of_matched_edges a T K tc ko sub] with g ge angular h he ch hs
  obtain ⟨M,N,sm,sn,pm,pn,inner,outer,next,ia,oa,bdM,bdN⟩ := ge h he ch hs
  obtain ⟨J,e,bd⟩ := paired_mesh_partition E B h be hs M N sm sn pm pn inner outer next ia oa
  classical
  let K' (i : J.ι) : Set Circle := if hi : i ≠ J.core then K (e.symm ⟨i,hi⟩) else ∅
  have KK (i : ι) : K' (e i).val = K i := by
    simp only [K',dite_eq_left (e i).property]
    rw [e.symm_apply_apply]
  have ctrl (i : ι) :
      (∀ z : Circle × I, (a z).val ∈ frontier (J.D (e i).val).A → z.1 ∈ K i) ∧
      (∀ z : Circle × I, (a z).val ∈ frontier (J.E (e i).val).A → z.1 ∈ K i) :=
    angular i _ _ h he (by rw [(bd i).1]; exact bdM i) (by rw [(bd i).2]; exact bdN i)
  refine ⟨J,K',?_,?_,?_⟩
  · intro i hi z hz w hw
    let j := e.symm ⟨i,hi⟩
    have eq : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
    rw [← eq,KK] at hz hw
    exact diam j z hz w hw
  · intro i hi z hz
    let j := e.symm ⟨i,hi⟩
    have eq : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
    rw [← eq,KK]
    exact (ctrl j).1 z (eq.symm ▸ hz)
  · intro i hi z hz
    let j := e.symm ⟨i,hi⟩
    have eq : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
    rw [← eq,KK]
    exact (ctrl j).2 z (eq.symm ▸ hz)

end Surface.Disk
end
