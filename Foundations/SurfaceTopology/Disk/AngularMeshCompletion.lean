/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.CyclicGrid

@[expose] public section
open Set Function Metric Topology Filter Surface Surface.Annulus
open scoped unitInterval
noncomputable section
namespace Surface.Disk
variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- Proper parametrized seams have exactly their two prescribed endpoint
incidences. The entire closed seam lies in the closed annulus. -/
theorem proper_seam_incidence (B E : IsotopyCell S) (sub : B.A ⊆ interior E.A)
    {x y : S} (p : Path x y) (hx : x ∈ frontier B.A) (hy : y ∈ frontier E.A)
    (proper : ∀ t : I, 0 < t → t < 1 → p t ∈ interior E.A \ B.A) :
    range p ∩ frontier B.A = {x} ∧ range p ∩ frontier E.A = {y} ∧
      range p ⊆ E.A \ interior B.A := by
  have xb : x ∈ B.A := B.closed.closure_subset hx.1
  have ye : y ∈ E.A := E.closed.closure_subset hy.1
  have yb : y ∉ B.A := fun m => hy.2 (sub m)
  have xe : x ∉ frontier E.A := fun m => m.2 (sub xb)
  have cases (t : I) : t = 0 ∨ t = 1 ∨ (0 < t ∧ t < 1) := by
    rcases eq_or_ne t 0 with rfl|h0
    · exact Or.inl rfl
    rcases eq_or_ne t 1 with rfl|h1
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr ⟨bot_lt_iff_ne_bot.mpr h0,lt_top_iff_ne_top.mpr h1⟩)
  refine ⟨Subset.antisymm ?_ ?_,Subset.antisymm ?_ ?_,?_⟩
  · rintro _ ⟨⟨t,rfl⟩,ht⟩
    rcases cases t with rfl|rfl|m
    · exact p.source
    · exact (yb (B.closed.closure_subset ((p.target ▸ ht).1))).elim
    · exact ((proper t m.1 m.2).2 (B.closed.closure_subset ht.1)).elim
  · rintro _ rfl
    exact ⟨⟨0,p.source⟩,hx⟩
  · rintro _ ⟨⟨t,rfl⟩,ht⟩
    rcases cases t with rfl|rfl|m
    · exact (xe (p.source ▸ ht)).elim
    · exact p.target
    · exact (ht.2 (proper t m.1 m.2).1).elim
  · rintro _ rfl
    exact ⟨⟨1,p.target⟩,hy⟩
  · rintro _ ⟨t,rfl⟩
    rcases cases t with rfl|rfl|m
    · rw [p.source]
      exact ⟨interior_subset (sub xb),hx.2⟩
    · rw [p.target]
      exact ⟨ye,fun m => yb (interior_subset m)⟩
    · exact ⟨interior_subset (proper t m.1 m.2).1,fun a => (proper t m.1 m.2).2 (interior_subset a)⟩

/-- The abstract AnnularMesh is instantiated by a perturbed angular
grid on the inner boundary and the regular angular grid on the outer
boundary, with prescribed proper pairwise disjoint crosscuts. -/
def annularGridMesh {n : ℕ} (hn : 2 < n) (B E : IsotopyCell S)
    (sub : B.A ⊆ interior E.A)
    (f g : Circle → S) (cf : Continuous f) (cg : Continuous g)
    (fi : Injective f) (gi : Injective g)
    (fr : range f = frontier B.A) (gr : range g = frontier E.A)
    (w : Fin n → ℝ) (hw : ∀ i, w i ∈ Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4))
    (p : ∀ i : Fin n, Path (f (circleGrid n (w i))) (g (circleGrid n i.val)))
    (pi : ∀ i, Injective (p i)) (pd : ∀ i j, i ≠ j → Disjoint (range (p i)) (range (p j)))
    (proper : ∀ i t, 0 < t → t < 1 → p i t ∈ interior E.A \ B.A) :
    AnnularMesh (Fin n) (frontier B.A) (frontier E.A) := by
  let sa (i : Fin n) := gridArc (by omega : 0 < n) w i
  let sb (i : Fin n) := gridOtherArc (by omega : 0 < n) w i
  let ta (i : Fin n) := gridArc (by omega : 0 < n) (gridRegular n) i
  let tb (i : Fin n) := gridOtherArc (by omega : 0 < n) (gridRegular n) i
  let a (i : Fin n) := (sa i).map cf
  let b (i : Fin n) := (sb i).map cf
  let c (i : Fin n) := (ta i).map cg
  let d (i : Fin n) := (tb i).map cg
  have hsa (i : Fin n) : range (a i) = f '' range (sa i) := range_comp f (sa i)
  have hsb (i : Fin n) : range (b i) = f '' range (sb i) := range_comp f (sb i)
  have hta (i : Fin n) : range (c i) = g '' range (ta i) := range_comp g (ta i)
  have htb (i : Fin n) : range (d i) = g '' range (tb i) := range_comp g (tb i)
  obtain ⟨si,su,sm,sr⟩ := cyclic_grid_arcs hn w hw
  obtain ⟨ti,tu,tm,tr⟩ := cyclic_grid_arcs hn (gridRegular n) (gridRegular_mem n)
  have ends (i : Fin n) := proper_seam_incidence B E sub (p i)
    (fr ▸ mem_range_self _) (gr ▸ mem_range_self _) (proper i)
  refine {
    x := fun i => f (circleGrid n (w i))
    y := fun i => g (circleGrid n i.val)
    next := gridNext
    next_ne := gridNext_ne (by omega)
    seam := p
    inner := a
    innerOther := b
    outer := c
    outerOther := d
    si := pi
    sep := pd
    sc := fun i => (ends i).1
    sd := fun i => (ends i).2.1
    ai := fun i => ⟨fi.comp (si i).1,fi.comp (si i).2⟩
    bi := fun i => ⟨gi.comp (ti i).1,gi.comp (ti i).2⟩
    ac := ?_
    bc := ?_
    am := ?_
    bm := ?_
    restA := ?_
    restB := ?_
    third := gridNext_third hn
    distinct := ?_ }
  · intro i
    rw [hsa,hsb,← image_union,show range (sa i) ∪ range (sb i) = univ from su i,image_univ,fr]
  · intro i
    rw [hta,htb,← image_union,show range (ta i) ∪ range (tb i) = univ from tu i,image_univ,gr]
  · intro i
    rw [hsa,hsb,← image_inter fi,show range (sa i) ∩ range (sb i) =
      {circleGrid n (w i),circleGrid n (w (gridNext i))} from sm i,image_pair]
  · intro i
    rw [hta,htb,← image_inter gi,show range (ta i) ∩ range (tb i) =
      {circleGrid n i.val,circleGrid n (gridNext i).val} from tm i,image_pair]
  · intro i j ji jn
    rw [Set.mem_sdiff,hsb,hsa]
    have h := sr i j ji jn
    exact ⟨mem_image_of_mem f h.1,fun m => h.2 (fi.mem_set_image.mp m)⟩
  · intro i j ji jn
    rw [Set.mem_sdiff,htb,hta]
    have h := tr i j ji jn
    exact ⟨mem_image_of_mem g h.1,fun m => h.2 (gi.mem_set_image.mp m)⟩
  · intro i j ne
    obtain ⟨z,hz,hnz⟩ := regular_grid_distinct hn i j ne
    rw [hta,hta]
    exact ⟨g z,mem_image_of_mem g hz,fun m => hnz (gi.mem_set_image.mp m)⟩

/-- The exact edges of a grid mesh, without any interior or boundary
correspondence assumptions beyond the actual construction. -/
theorem annularGridMesh_edges {n : ℕ} (hn : 2 < n) (B E : IsotopyCell S)
    (sub : B.A ⊆ interior E.A)
    (f g : Circle → S) (cf : Continuous f) (cg : Continuous g)
    (fi : Injective f) (gi : Injective g)
    (fr : range f = frontier B.A) (gr : range g = frontier E.A)
    (w : Fin n → ℝ) (hw : ∀ i, w i ∈ Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4))
    (p : ∀ i : Fin n, Path (f (circleGrid n (w i))) (g (circleGrid n i.val)))
    (pi : ∀ i, Injective (p i)) (pd : ∀ i j, i ≠ j → Disjoint (range (p i)) (range (p j)))
    (proper : ∀ i t, 0 < t → t < 1 → p i t ∈ interior E.A \ B.A)
    (i : Fin n) :
    (annularGridMesh hn B E sub f g cf cg fi gi fr gr w hw p pi pd proper).edges i =
    (range (p i) ∪ range (p (gridNext i))) ∪
      (f '' range (gridArc (by omega : 0 < n) w i) ∪
        g '' range (gridArc (by omega : 0 < n) (gridRegular n) i)) := by
  change (range (p i) ∪ range (p (gridNext i))) ∪
    (range (f ∘ gridArc (by omega : 0 < n) w i) ∪
      range (g ∘ gridArc (by omega : 0 < n) (gridRegular n) i)) = _
  rw [range_comp,range_comp]

/-- All of AngularMeshInput is now proved for the fixed bicollar
with B at its middle level. No topological extension hypothesis remains.

The windows are selected before the homeomorphism. The pulled-back
contacts have real lifts in the disjoint vertex intervals, the
consecutive and complementary arcs are precisely the periodic grid
segments, and both meshes have the identical successor function. -/
theorem angularMeshInput_of_mid [CompactSpace S]
    (L B O : IsotopyCell S) (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (bm : ∀ z s, (a (z,s)).val ∈ B.A ↔ s ≤ collarMid)
    (mid : frontier B.A = annulusLevel a collarMid) :
    AngularMeshInput L B O a := by
  intro r rp rl l u C E lm mu width cb be eo cf ef cm em
  obtain ⟨n,hn,diam⟩ := arbitrarily_small_angular_grid r rp
  have np : 0 < n := by omega
  let z (i : Fin n) := circleGrid n i.val
  let W (i : Fin n) := circleGrid n '' Ioo ((i.val:ℝ)-1/4) ((i.val:ℝ)+1/4)
  let T (i : Fin n) := circleGrid n '' Icc ((i.val:ℝ)-1/4) ((i.val:ℝ)+5/4)
  let K (i : Fin n) := circleGrid n '' Ioo ((i.val:ℝ)-1/2) ((i.val:ℝ)+3/2)
  have wo (i : Fin n) : IsOpen (W i) := circleGrid_isOpenMap np _ isOpen_Ioo
  have wp (i : Fin n) : IsPathConnected (W i) :=
    ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr (by linarith))).image (circleGrid_continuous n)
  have wz (i : Fin n) : z i ∈ W i := ⟨i.val,⟨by linarith,by linarith⟩,rfl⟩
  have tc (i : Fin n) : IsCompact (T i) := isCompact_Icc.image (circleGrid_continuous n)
  have ko (i : Fin n) : IsOpen (K i) := circleGrid_isOpenMap np _ isOpen_Ioo
  have tk (i : Fin n) : T i ⊆ K i := image_mono (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have wt (i : Fin n) : W i ∪ W (gridNext i) ⊆ T i := gridWindow_in_sector hn i
  have wk (i : Fin n) : W i ⊆ K i := subset_union_left.trans ((wt i).trans (tk i))
  have wnk (i : Fin n) : W (gridNext i) ⊆ K i := subset_union_right.trans ((wt i).trans (tk i))
  have ev := paired_level_seams a mid bm l u (lm.trans mu) mu
    (fun z => (cm z l).mpr le_rfl) em ef z W wo wp wz (circleGrid_windows_disjoint (by omega))
  let : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  refine ⟨Fin n,inferInstance,inferInstance,T,K,tc,ko,tk,diam,?_⟩
  filter_upwards [ev] with v ve h he ch hs
  obtain ⟨b,w,p,q,contact,inj,sep,proper,ranges⟩ := ve h he ch hs
  choose t ht eq using fun i => (contact i).2.2.1
  let f (s : Circle) := (a (s,collarMid)).val
  let g (s : Circle) := (a (s,u)).val
  have ff : Continuous f := continuous_subtypeVal.comp (a.continuous.comp (continuous_id.prodMk continuous_const))
  have fg : Continuous g := continuous_subtypeVal.comp (a.continuous.comp (continuous_id.prodMk continuous_const))
  have fi : Injective f := fun x y e => congrArg Prod.fst (a.injective (Subtype.ext e))
  have gi : Injective g := fun x y e => congrArg Prod.fst (a.injective (Subtype.ext e))
  have fr : range f = frontier B.A := mid.symm
  have gr : range g = frontier E.A := ef.symm
  let H := B.imageHomeomorph h
  have hr : range (h ∘ f) = frontier H.A := by
    change _ = frontier (h '' B.A)
    rw [range_comp,fr,h.image_frontier]
  let ps (i : Fin n) : Path ((h ∘ f) (circleGrid n (t i))) (g (circleGrid n i.val)) :=
    (p i).cast (by change h (a (circleGrid n (t i),collarMid)).val = _; rw [eq i]; exact (contact i).2.2.2) rfl
  let qs (i : Fin n) : Path (f (circleGrid n (t i))) (g (circleGrid n i.val)) :=
    (q i).cast (by change (a (circleGrid n (t i),collarMid)).val = _; rw [eq i]) rfl
  have pi (i : Fin n) : Injective (ps i) := (inj i).1
  have qi (i : Fin n) : Injective (qs i) := (inj i).2
  have pd (i j : Fin n) (ne : i ≠ j) : Disjoint (range (ps i)) (range (ps j)) := (sep i j ne).1
  have qd (i j : Fin n) (ne : i ≠ j) : Disjoint (range (qs i)) (range (qs j)) := (sep i j ne).2
  have pm (i : Fin n) (s : I) (lo : 0 < s) (hi : s < 1) :
      ps i s ∈ interior E.A \ H.A := (proper i s lo hi).1
  have qm (i : Fin n) (s : I) (lo : 0 < s) (hi : s < 1) :
      qs i s ∈ interior E.A \ B.A := (proper i s lo hi).2
  let M := annularGridMesh hn H E hs (h ∘ f) g (h.continuous.comp ff) fg (h.injective.comp fi) gi hr gr t ht ps pi pd pm
  let N := annularGridMesh hn B E be f g ff fg fi gi fr gr t ht qs qi qd qm
  have pbound (i : Fin n) : range (ps i) ⊆ E.A \ interior H.A :=
    (proper_seam_incidence H E hs (ps i) (hr ▸ mem_range_self _) (gr ▸ mem_range_self _) (pm i)).2.2
  have qbound (i : Fin n) : range (qs i) ⊆ E.A \ interior B.A :=
    (proper_seam_incidence B E be (qs i) (fr ▸ mem_range_self _) (gr ▸ mem_range_self _) (qm i)).2.2
  let P (s : Circle × I) := (a s).val
  have pK (i j : Fin n) (sub : W j ⊆ K i) :
      range (ps j) ⊆ P '' (K i ×ˢ univ) := by
    exact (show range (ps j) ⊆ range (p j) ∪ range (q j) from subset_union_left).trans
      ((ranges j).trans (image_mono fun x hx => ⟨sub hx.1,mem_univ _⟩))
  have qK (i j : Fin n) (sub : W j ⊆ K i) :
      range (qs j) ⊆ P '' (K i ×ˢ univ) := by
    exact (show range (qs j) ⊆ range (p j) ∪ range (q j) from subset_union_right).trans
      ((ranges j).trans (image_mono fun x hx => ⟨sub hx.1,mem_univ _⟩))
  have innerK (i : Fin n) :
      range (gridArc np t i) ⊆ T i := gridArc_in_sector hn t ht i
  have outerK (i : Fin n) :
      range (gridArc np (gridRegular n) i) ⊆ T i :=
    gridArc_in_sector hn _ (gridRegular_mem n) i
  have fm (i : Fin n) : f '' range (gridArc np t i) ⊆ P '' (K i ×ˢ univ) := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨(s,collarMid),⟨tk i (innerK i hs),mem_univ _⟩,rfl⟩
  have gm (i : Fin n) : g '' range (gridArc np (gridRegular n) i) ⊆ P '' (K i ×ˢ univ) := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨(s,u),⟨tk i (outerK i hs),mem_univ _⟩,rfl⟩
  refine ⟨M,N,pbound,qbound,pm,qm,?_,rfl,rfl,?_,fun i => rfl,?_,?_⟩
  · intro i
    change f (circleGrid n (t i)) = h.symm (h (f (circleGrid n (t i))))
    exact (h.symm_apply_apply _).symm
  · intro i
    change h.symm '' range ((h ∘ f) ∘ gridArc np t i) = range (f ∘ gridArc np t i)
    rw [range_comp,range_comp,image_image]
    simp
  · intro i
    change M.edges i ⊆ h '' (f '' T i) ∪ P '' (K i ×ˢ univ)
    rw [show M.edges i = _ from annularGridMesh_edges hn H E hs (h ∘ f) g
      (h.continuous.comp ff) fg (h.injective.comp fi) gi hr gr t ht ps pi pd pm i]
    apply union_subset
    · exact (union_subset (pK i i (wk i)) (pK i (gridNext i) (wnk i))).trans subset_union_right
    · apply union_subset
      · rintro _ ⟨s,hsi,rfl⟩
        exact Or.inl (mem_image_of_mem h (mem_image_of_mem f (innerK i hsi)))
      · exact (gm i).trans subset_union_right
  · intro i
    change N.edges i ⊆ P '' (K i ×ˢ univ)
    rw [show N.edges i = _ from annularGridMesh_edges hn B E be f g ff fg fi gi fr gr t ht qs qi qd qm i]
    exact union_subset (union_subset (qK i i (wk i)) (qK i (gridNext i) (wnk i))) (union_subset (fm i) (gm i))

/-- There is no remaining partition hypothesis. A fixed bicollar
admits all the narrow paired Jordan partitions. -/
theorem narrowBoundaryPartitions_of_mid [CompactSpace S] [ChartedSpace Plane S]
    (L B O : IsotopyCell S) (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (bm : ∀ z s, (a (z,s)).val ∈ B.A ↔ s ≤ collarMid)
    (mid : frontier B.A = annulusLevel a collarMid) :
    NarrowBoundaryPartitions L B O a :=
  narrow_boundaries_of_angular_meshes L B O a (angularMeshInput_of_mid L B O a bm mid)

/-- The controlled JordanPartition exists for every sufficiently small
perturbation, with the original inner disk and a suitably thin support. -/
theorem thinPartitionControl_of_mid [CompactSpace S] [ChartedSpace Plane S]
    (L B O : IsotopyCell S) (bo : B.A ⊆ interior O.A)
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (bm : ∀ z s, (a (z,s)).val ∈ B.A ↔ s ≤ collarMid)
    (mid : frontier B.A = annulusLevel a collarMid) :
    ThinPartitionControl O B (fun z => (a z).val) :=
  thin_partition_control_of_narrow_boundaries L B O bo a bm mid
    (narrowBoundaryPartitions_of_mid L B O a bm mid)

end Surface.Disk
end
