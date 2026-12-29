/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.CyclicSectors
public import Foundations.SurfaceTopology.Disk.ThinCollar

@[expose] public section
open Set Function Metric Topology Filter Surface Surface.Annulus Surface.Separation Thurston Thurston.Sphere
open scoped OnePoint unitInterval
open Pants
noncomputable section
namespace Surface.Disk
variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- Compact-open proximity moves the entire prescribed compact arc,
not just its endpoints, into the same angular window in a fixed collar. -/
theorem angular_windows_of_compact_arcs {L O : IsotopyCell S}
    {ι : Type} [Finite ι]
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (T K : ι → Set Circle) (tc : ∀ i, IsCompact (T i))
    (ko : ∀ i, IsOpen (K i)) (sub : ∀ i, T i ⊆ K i) :
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ i w, w ∈ T i → ∀ z : Circle × I,
        g (a (w,collarMid)).val = (a z).val → z.1 ∈ K i := by
  let p (z : Circle × I) := (a z).val
  have cp : Continuous p := continuous_subtypeVal.comp a.continuous
  have ip : Injective p := Subtype.val_injective.comp a.injective
  have ev : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ i, MapsTo g (p '' (T i ×ˢ {collarMid})) (p '' ((K i)ᶜ ×ˢ univ))ᶜ := by
    apply eventually_all.mpr
    intro i
    apply ContinuousMap.eventually_mapsTo ((tc i).prod isCompact_singleton |>.image cp)
      (((ko i).isClosed_compl.isCompact.prod isCompact_univ).image cp).isClosed.isOpen_compl
    intro x hx hy
    obtain ⟨⟨w,t⟩,hw,rfl⟩ := hx
    obtain ⟨⟨z,s⟩,hz,eq⟩ := hy
    have e := ip eq
    exact hz.1 ((congrArg Prod.fst e).symm ▸ sub i hw.1)
  filter_upwards [ev] with g ge i w hw z eq
  by_contra hn
  exact ge i ⟨(w,collarMid),⟨hw,rfl⟩,rfl⟩ ⟨z,⟨hn,mem_univ _⟩,eq.symm⟩

/-- Angular control from four prescribed boundary arcs of each sector.
The entire moving inner arc is controlled by the previous lemma and
the other three arcs are controlled by their own windows. -/
theorem angular_control_of_matched_edges {L O : IsotopyCell S}
    {ι : Type} [Finite ι]
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (T K : ι → Set Circle) (tc : ∀ i, IsCompact (T i))
    (ko : ∀ i, IsOpen (K i)) (sub : ∀ i, T i ⊆ K i) :
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ i (U V : Set S) (h : S ≃ₜ S),
        h.toContinuousMap = g →
        frontier U ⊆ (h '' ((fun w : Circle => (a (w,collarMid)).val) '' T i)) ∪
          ((fun z : Circle × I => (a z).val) '' (K i ×ˢ univ)) →
        frontier V ⊆ (fun z : Circle × I => (a z).val) '' (K i ×ˢ univ) →
        (∀ z : Circle × I, (a z).val ∈ frontier U → z.1 ∈ K i) ∧
        (∀ z : Circle × I, (a z).val ∈ frontier V → z.1 ∈ K i) := by
  filter_upwards [angular_windows_of_compact_arcs a T K tc ko sub] with g ge i U V h he u v
  have angle (z : Circle × I)
      (hz : (a z).val ∈ (fun z : Circle × I => (a z).val) '' (K i ×ˢ univ)) :
      z.1 ∈ K i := by
    obtain ⟨w,hw,eq⟩ := hz
    exact (a.injective (Subtype.ext eq)) ▸ hw.1
  refine ⟨fun z hz => ?_,fun z hz => angle z (v hz)⟩
  rcases u hz with b|b
  · obtain ⟨x,⟨w,hw,rfl⟩,eq⟩ := b
    subst g
    exact ge i w hw z eq
  · exact angle z b

/-- A homeomorphic embedded disk on a surface is an isotopy cell:
ambient frontier is exactly its boundary circle. -/
def IsotopyCell.ofParam [ChartedSpace Plane S] {A : Set S} (e : UnitDisk ≃ₜ A) :
    IsotopyCell S :=
  let d := DiskRegion.of_homeomorph e
  ⟨A,e,fun z => by
    rw [(isCompact_iff_compactSpace.mpr e.compactSpace).isClosed.frontier_eq]
    have norm := mem_closedBall_zero_iff.mp z.property
    exact ⟨fun h => le_antisymm norm (not_lt.mp (mt (d.interior_eq z).mpr h.2)),
      fun h => ⟨(e z).property,fun k => (lt_irrefl (1:ℝ)) (h ▸ (d.interior_eq z).mp k)⟩⟩⟩

/-- The cyclic filling theorem on an arbitrary surface: transfer the
containing disk to a sphere disk, fill the labeled Jordan sectors there,
and transport their exact boundaries back. -/
theorem _root_.Surface.Annulus.AnnularMesh.surface_cells [ChartedSpace Plane S]
    {ι : Type} [Fintype ι] [Nonempty ι] (O B : IsotopyCell S)
    (sub : B.A ⊆ interior O.A)
    (M : AnnularMesh ι (frontier B.A) (frontier O.A))
    (seams : ∀ i, range (M.seam i) ⊆ O.A \ interior B.A)
    (proper : ∀ i t, 0 < t → t < 1 → M.seam i t ∈ interior O.A \ B.A) :
    ∃ D : ι → IsotopyCell S,
      (∀ i, frontier (D i).A = M.edges i) ∧
      (⋃ i, (D i).A) = O.A \ interior B.A ∧
      ∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A := by
  classical
  obtain ⟨H,cv,ov,bd⟩ := sphere_two_cells
  let A := H false
  let e : O.A ≃ₜ A.A := O.e.symm.trans A.e
  let f (x : S) : Y := if hx : x ∈ O.A then (e ⟨x,hx⟩).val else (A.e diskCenter).val
  let g (y : Y) : S := if hy : y ∈ A.A then (e.symm ⟨y,hy⟩).val else (O.e diskCenter).val
  have fe (x : O.A) : f x.val = (e x).val := by simp [f,x.property]
  have ge (x : A.A) : g x.val = (e.symm x).val := by simp [g,x.property]
  have cf : ContinuousOn f O.A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp e.continuous).congr (fun x => (fe x).symm)
  have cg : ContinuousOn g A.A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp e.symm.continuous).congr (fun x => (ge x).symm)
  have fi : InjOn f O.A := fun x hx y hy eq =>
    congrArg Subtype.val (e.injective (Subtype.ext ((fe ⟨x,hx⟩).symm.trans (eq.trans (fe ⟨y,hy⟩)))))
  have gi : InjOn g A.A := fun x hx y hy eq =>
    congrArg Subtype.val (e.symm.injective (Subtype.ext ((ge ⟨x,hx⟩).symm.trans (eq.trans (ge ⟨y,hy⟩)))))
  have fa : MapsTo f O.A A.A := fun x hx => (fe ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).property
  have go : MapsTo g A.A O.A := fun x hx => (ge ⟨x,hx⟩).symm ▸ (e.symm ⟨x,hx⟩).property
  have gf (x : S) (hx : x ∈ O.A) : g (f x) = x := by
    rw [fe ⟨x,hx⟩,ge (e ⟨x,hx⟩),e.symm_apply_apply]
  have fg (y : Y) (hy : y ∈ A.A) : f (g y) = y := by
    rw [ge ⟨y,hy⟩,fe (e.symm ⟨y,hy⟩),e.apply_symm_apply]
  have fo : f '' O.A = A.A := by
    refine Subset.antisymm (mapsTo_iff_image_subset.mp fa) ?_
    exact fun y hy => ⟨g y,go hy,fg y hy⟩
  have es (x : O.A) : x.val ∈ interior O.A ↔ (e x).val ∈ interior A.A := by
    let z := O.e.symm x
    have hz : O.e z = x := O.e.apply_symm_apply x
    rw [← hz,O.interior_iff]
    change ‖z.val‖ < 1 ↔ (A.e (O.e.symm (O.e z))).val ∈ interior A.A
    rw [O.e.symm_apply_apply,A.interior_iff]
  have inO (x : S) (hx : x ∈ O.A) : x ∈ interior O.A ↔ f x ∈ interior A.A :=
    (es ⟨x,hx⟩).trans (by rw [fe ⟨x,hx⟩])
  let F (z : UnitDisk) := f (B.e z).val
  have cF : Continuous F := cf.comp_continuous (continuous_subtypeVal.comp B.e.continuous)
    (fun z => interior_subset (sub (B.e z).property))
  have iF : Injective F := fun x y eq => B.e.injective (Subtype.ext
    (fi (interior_subset (sub (B.e x).property)) (interior_subset (sub (B.e y).property)) eq))
  let K := range F
  have KR : K = f '' B.A := by
    change range (f ∘ (Subtype.val ∘ B.e)) = _
    rw [range_comp, B.e.surjective.range_comp,Subtype.range_val]
  have ks : K ⊆ interior A.A := by
    rw [KR]
    rintro _ ⟨x,hx,rfl⟩
    exact (inO _ (interior_subset (sub hx))).mp (sub hx)
  have bm (x : O.A) : x.val ∈ B.A ↔ (e x).val ∈ K := by
    rw [KR,← fe]
    exact ⟨fun h => mem_image_of_mem f h,fun h => by
      obtain ⟨y,hy,eq⟩ := h
      exact (fi (interior_subset (sub hy)) x.property eq) ▸ hy⟩
  have beq : (Subtype.val : O.A → S) ⁻¹' B.A =
      e ⁻¹' ((Subtype.val : A.A → Y) ⁻¹' K) := ext bm
  have im (x : O.A) : x.val ∈ interior B.A ↔ (e x).val ∈ interior K := by
    change x ∈ Subtype.val ⁻¹' interior B.A ↔
      x ∈ e ⁻¹' ((Subtype.val : A.A → Y) ⁻¹' interior K)
    rw [subtype_preimage_interior_of_subset_interior sub,
      subtype_preimage_interior_of_subset_interior ks,beq,e.preimage_interior]
  have kc : IsClosed K := (isCompact_range cF).isClosed
  have bmap (x : O.A) : x.val ∈ frontier B.A ↔ (e x).val ∈ frontier K := by
    rw [B.closed.frontier_eq,kc.frontier_eq]
    exact and_congr (bm x) (not_congr (im x))
  let C : IsotopyCell Y := ⟨K,(cF.isClosedEmbedding iF).isEmbedding.toHomeomorph,
    fun z => by
      change f (B.e z).val ∈ frontier K ↔ _
      rw [fe ⟨(B.e z).val,interior_subset (sub (B.e z).property)⟩]
      exact (bmap ⟨(B.e z).val,interior_subset (sub (B.e z).property)⟩).symm.trans (B.boundary z)⟩
  have cA : frontier B.A ⊆ O.A := fun _ hx => interior_subset (sub (B.closed.closure_subset hx.1))
  have dA : frontier O.A ⊆ O.A := fun _ hx => O.closed.closure_subset hx.1
  have fC : f '' frontier B.A = frontier C.A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [fe ⟨y,cA hy⟩]
      exact (bmap ⟨y,cA hy⟩).mp hy
    · intro hx
      have ha : x ∈ A.A := interior_subset (ks (kc.closure_subset hx.1))
      refine ⟨g x,?_,fg x ha⟩
      exact (bmap (e.symm ⟨x,ha⟩)).mpr (by rwa [e.apply_symm_apply]) |> fun h => (ge ⟨x,ha⟩).symm ▸ h
  have fD : f '' frontier O.A = frontier A.A := by
    have bdmap (x : O.A) : x.val ∈ frontier O.A ↔ (e x).val ∈ frontier A.A := by
      rw [O.closed.frontier_eq,A.closed.frontier_eq]
      exact and_congr (iff_of_true x.property (e x).property) (not_congr (es x))
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [fe ⟨y,dA hy⟩]
      exact (bdmap ⟨y,dA hy⟩).mp hy
    · intro hx
      have ha := A.closed.closure_subset hx.1
      refine ⟨g x,?_,fg x ha⟩
      exact (ge ⟨x,ha⟩).symm ▸ (bdmap (e.symm ⟨x,ha⟩)).mpr (by rwa [e.apply_symm_apply])
  let M₁ := M.map f cf fi cA dA (fun i => (seams i).trans sdiff_subset)
  let M' : AnnularMesh ι (frontier C.A) (frontier A.A) := fD ▸ fC ▸ M₁
  have transport {C D C' D' : Set Y} (Q : AnnularMesh ι C D)
      (ec : C = C') (ed : D = D') (i : ι) :
      let Q' : AnnularMesh ι C' D' := ed ▸ ec ▸ Q
      Q'.edges i = Q.edges i ∧ ∀ t, Q'.seam i t = Q.seam i t := by
    subst C'
    subst D'
    exact ⟨rfl,fun _ => rfl⟩
  have M'edge (i : ι) : M'.edges i = f '' M.edges i :=
    (transport M₁ fC fD i).1.trans (M.map_edges f cf fi cA dA _ i)
  have mp (i : ι) (t : I) : M'.seam i t = f (M.seam i t) :=
    (transport M₁ fC fD i).2 t
  have M'range (i : ι) : range (M'.seam i) = f '' range (M.seam i) := by
    rw [funext (mp i)]
    exact range_comp f (M.seam i)
  obtain ⟨p,hp⟩ := C.interior_connected.nonempty
  obtain ⟨q,hq⟩ := (H true).interior_connected.nonempty
  have qout : q ∉ A.A := fun h => (ov false true (by decide) ⟨h,interior_subset hq⟩).2.2 hq
  have sp := sphere_cell_inside_side C hp
  have sq := sphere_cell_outside_side A qout
  have pc : p ∉ frontier C.A := fun h => h.2 hp
  have qc : q ∉ frontier C.A := fun h => qout (interior_subset (ks (C.closed.closure_subset h.1)))
  have pa : p ∉ frontier A.A := fun h => h.2 (ks (interior_subset hp))
  have qa : q ∉ frontier A.A := fun h => qout (A.closed.closure_subset h.1)
  have dis : Disjoint (frontier C.A) (frontier A.A) :=
    disjoint_left.mpr fun _ a b => b.2 (ks (C.closed.closure_subset a.1))
  have sides : OuterSides {p,q} (frontier C.A) (frontier A.A) p q := by
    refine ⟨by simp,by simp,?_,?_,?_,?_⟩
    · rw [sp,sq]
      exact disjoint_left.mpr fun _ a b => b (interior_subset (ks (interior_subset a)))
    · rw [sp]
      exact disjoint_left.mpr fun _ a b => b.2 (ks (interior_subset a))
    · rw [sq]
      exact disjoint_left.mpr fun _ a b => a (interior_subset (ks (C.closed.closure_subset b.1)))
    · rintro z (rfl|h)
      · exact Or.inl (sp.symm ▸ hp)
      · exact Or.inr ((mem_singleton_iff.mp h).symm ▸ mem_connectedComponentIn qa)
  have br : betweenRegion (frontier C.A) (frontier A.A) p q = A.A \ interior C.A := by
    rw [betweenRegion,sp,sq]
    ext z; simp only [mem_compl_iff,mem_union,Set.mem_sdiff,not_or,not_not]; exact and_comm
  have rs (i : ι) : range (M'.seam i) ⊆ frontier C.A ∪ side (frontier C.A) q := by
    rw [M'range i,sphere_cell_outside_side C (fun m => qout (interior_subset (ks m)))]
    rintro _ ⟨x,hx,rfl⟩
    have hx' := seams i hx
    have no : f x ∉ interior C.A := fun h => hx'.2 ((im ⟨x,hx'.1⟩).mpr (by rwa [← fe]))
    by_cases b : f x ∈ C.A
    · exact Or.inl ⟨subset_closure b,no⟩
    · exact Or.inr b
  have ro (i : ι) : Disjoint (range (M'.seam i)) (side (frontier A.A) q) := by
    rw [M'range i,sq]
    exact disjoint_left.mpr fun z ⟨x,hx,eq⟩ no => no (eq ▸ fa (seams i hx).1)
  have mid (i : ι) : MapsTo (M'.seam i) (Ioo 0 1)
      (betweenRegion (frontier C.A) (frontier A.A) p q \ (frontier C.A ∪ frontier A.A)) := by
    intro t ht
    rw [mp,br]
    have m := proper i t ht.1 ht.2
    have xo := interior_subset m.1
    have ni : f (M.seam i t) ∉ C.A := by
      exact fun h => m.2 ((bm ⟨_,xo⟩).mpr (by rwa [← fe]))
    refine ⟨⟨fa xo,fun h => ni (interior_subset h)⟩,?_⟩
    rintro (h|h)
    · exact ni (C.closed.closure_subset h.1)
    · exact h.2 ((inO _ xo).mp m.1)
  obtain ⟨W,Wi,hW,edges,cover⟩ := M'.cells sides C.boundary_jordan A.boundary_jordan
    (disjoint_right.mpr (by rintro z (rfl|h); exact pc; exact (mem_singleton_iff.mp h).symm ▸ qc))
    (disjoint_right.mpr (by rintro z (rfl|h); exact pa; exact (mem_singleton_iff.mp h).symm ▸ qa))
    dis rs ro mid
  obtain ⟨D,DA,DC,Do⟩ := hW.cells
  let E (i : ι) := D ⟨W i,mem_range_self i⟩
  have EA (i : ι) : (E i).A = closure (W i) := DA _
  have Ecover : (⋃ i, (E i).A) = A.A \ interior C.A := by rw [show (⋃ i, (E i).A) = ⋃ i, closure (W i) by simp only [EA],cover,br]
  have Esub (i : ι) : (E i).A ⊆ A.A :=
    fun _ m => (Ecover.subset (mem_iUnion.mpr ⟨i,m⟩)).1
  let pull (i : ι) : (E i).A → S := fun x => g x.val
  have cpull (i : ι) : Continuous (pull i) :=
    cg.comp_continuous continuous_subtypeVal (fun x => Esub i x.property)
  have ipull (i : ι) : Injective (pull i) := fun x y h =>
    Subtype.ext (gi (Esub i x.property) (Esub i y.property) h)
  let k (i : ι) := letI : CompactSpace (E i).A := (E i).e.compactSpace; (cpull i |>.isClosedEmbedding (ipull i)).isEmbedding.toHomeomorph
  let cells (i : ι) : IsotopyCell S := IsotopyCell.ofParam ((E i).e.trans (k i))
  have val (i : ι) (x : (E i).A) : (k i x).val = g x.val := rfl
  have cellA (i : ι) : (cells i).A = g '' (E i).A := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz⟩ := (k i).surjective ⟨x,hx⟩
      exact ⟨z.val,z.property,congrArg Subtype.val hz⟩
    · rintro ⟨z,hz,rfl⟩
      exact (k i ⟨z,hz⟩).property
  have cellBd (i : ι) : frontier (cells i).A = g '' frontier (E i).A := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz⟩ := (cells i).e.surjective ⟨x,(cells i).closed.closure_subset hx.1⟩
      have nz := ((cells i).boundary z).mp (by rwa [congrArg Subtype.val hz])
      exact ⟨((E i).e z).val,((E i).boundary z).mpr nz,congrArg Subtype.val hz⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨w,hw⟩ := (E i).e.surjective ⟨z,(E i).closed.closure_subset hz.1⟩
      have nw := ((E i).boundary w).mp (by rwa [congrArg Subtype.val hw])
      exact congrArg (fun x : (E i).A => g x.val) hw ▸ ((cells i).boundary w).mpr nw
  have Ebd (i : ι) : frontier (E i).A = M'.edges i := by
    rw [EA]
    calc
      frontier (closure (W i)) = closure (W i) \ W i := by
        rw [frontier,closure_closure,hW.regular (mem_range_self i)]
      _ = frontier (W i) := by rw [frontier,(hW.2.1 (W i) (mem_range_self i)).1.interior_eq]
      _ = M'.edges i := edges i
  have edgeSub (i : ι) : M.edges i ⊆ O.A := by
    unfold AnnularMesh.edges
    exact union_subset (union_subset ((seams i).trans sdiff_subset) ((seams _).trans sdiff_subset))
      (union_subset (subset_union_left.trans ((M.ac i).subset.trans cA))
        (subset_union_left.trans ((M.bc i).subset.trans dA)))
  have edgeEq (i : ι) : frontier (cells i).A = M.edges i := by
    rw [cellBd,Ebd,M'edge,image_image]
    exact image_congr (fun x hx => gf x (edgeSub i hx)) |>.trans (image_id _)
  refine ⟨cells,edgeEq,?_,?_⟩
  · simp only [cellA,← image_iUnion,Ecover]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨go hy.1,?_⟩
      intro h
      apply hy.2
      have m := (im (e.symm ⟨y,hy.1⟩)).mp ((ge ⟨y,hy.1⟩) ▸ h)
      rwa [e.apply_symm_apply] at m
    · intro hx
      refine ⟨f x,⟨fa hx.1,?_⟩,gf x hx.1⟩
      intro m
      exact hx.2 ((im ⟨x,hx.1⟩).mpr (by rwa [← fe]))
  · intro i j ne x hx
    rw [cellA i,cellA j] at hx
    obtain ⟨⟨u,hu,rfl⟩,v,hv,eq⟩ := hx
    have uv := gi (Esub j hv) (Esub i hu) eq
    have m := Do ⟨W i,mem_range_self i⟩ ⟨W j,mem_range_self j⟩
      (fun e => ne (Wi (congrArg Subtype.val e))) ⟨hu,uv ▸ hv⟩
    rw [cellBd]
    exact ⟨u,m,rfl⟩

end Surface.Disk
end
