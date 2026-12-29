/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.JordanFaces
public import Foundations.SurfaceTopology.Disk.VertexAnnulus
public import Foundations.SurfaceTopology.Curves.RectangleEdges

@[expose] public section
open Set Function Topology Surface Thurston Thurston.Sphere Surface.Curves Surface.Separation Surface.Disk
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Annulus
open Pants

/-- Each complementary pair of embedded arcs is uniquely determined by
its two endpoints, up to interchange. This uses actual closed arcs,
not a choice of angular orientation. -/
theorem path_pair_unique {X : Type} [TopologicalSpace X] [T2Space X]
    {x y : X} (a b c d : Path x y)
    (ai : Injective a) (bi : Injective b) (ci : Injective c) (di : Injective d)
    (un : range a ∪ range b = range c ∪ range d)
    (_ab : range a ∩ range b = {x,y}) (cd : range c ∩ range d = {x,y}) :
    (range a = range c ∧ range b = range d) ∨
    (range a = range d ∧ range b = range c) := by
  have ep (f : Path x y) : ({x,y} : Set X) ⊆ range f :=
    pair_subset_iff.mpr ⟨⟨0,f.source⟩,⟨1,f.target⟩⟩
  have middle (f : Path x y) (fi : Injective f) :
      IsPreconnected (range f \ {x,y}) ∧ (range f \ {x,y}).Nonempty := by
    have eq : range f \ {x,y} = f '' Ioo 0 1 := by
      ext z
      constructor
      · rintro ⟨⟨t,rfl⟩,h⟩
        refine ⟨t,⟨bot_lt_iff_ne_bot.mpr ?_,lt_top_iff_ne_top.mpr ?_⟩,rfl⟩
        · intro e; apply h; exact Or.inl ((congrArg f e).trans f.source)
        · intro e; apply h; exact Or.inr ((congrArg f e).trans f.target)
      · rintro ⟨t,ht,rfl⟩
        refine ⟨mem_range_self _,?_⟩
        rintro (e|e)
        · exact ht.1.ne' (fi (e.trans f.source.symm))
        · exact ht.2.ne (fi (e.trans f.target.symm))
    rw [eq]
    exact ⟨isPreconnected_Ioo.image _ f.continuous.continuousOn,
      (nonempty_Ioo.mpr (zero_lt_one : (0:I)<1)).image _⟩
  have one (f : Path x y) (fi : Injective f) (hs : range f ⊆ range c ∪ range d) :
      range f ⊆ range c ∨ range f ⊆ range d := by
    obtain ⟨co,ne⟩ := middle f fi
    have cover : range f \ {x,y} ⊆ range c ∪ range d := sdiff_subset.trans hs
    by_cases h : range f ⊆ range c
    · exact Or.inl h
    · right
      intro z hz
      by_contra n
      obtain ⟨w,hw,wn⟩ := not_subset.mp h
      have hz' : z ∈ range f \ {x,y} := ⟨hz,fun m => n (ep d m)⟩
      have hw' : w ∈ range f \ {x,y} := ⟨hw,fun m => wn (ep c m)⟩
      obtain ⟨v,hv,vc,vd⟩ := isPreconnected_closed_iff.mp co _ _
        (isCompact_range c.continuous).isClosed (isCompact_range d.continuous).isClosed
        cover ⟨z,hz',(hs hz).resolve_right n⟩ ⟨w,hw',(hs hw).resolve_left wn⟩
      exact hv.2 (cd.subset ⟨vc,vd⟩)
  have notboth (f g : Path x y) (fi : Injective f)
      (hg : range f ∩ range g = {x,y}) (h : range f ⊆ range g) : False := by
    obtain ⟨_,z,hz⟩ := middle f fi
    exact hz.2 (hg.subset ⟨hz.1,h hz.1⟩)
  have identify {f g u v : Path x y}
      (eq : range f ∪ range g = range u ∪ range v)
      (uv : range u ∩ range v = {x,y})
      (fu : range f ⊆ range u) (gv : range g ⊆ range v) :
      range f = range u ∧ range g = range v := by
    refine ⟨Subset.antisymm fu ?_,Subset.antisymm gv ?_⟩
    · intro z hz
      rcases eq.symm.subset (Or.inl hz) with m|m
      · exact m
      exact ep f (uv.subset ⟨hz,gv m⟩)
    · intro z hz
      rcases eq.symm.subset (Or.inr hz) with m|m
      · exact ep g (uv.subset ⟨fu m,hz⟩)
      exact m
  rcases one a ai (subset_union_left.trans un.subset) with ac|ad <;>
    rcases one b bi (subset_union_right.trans un.subset) with bc|bd
  · exfalso
    apply notboth d c di (inter_comm _ _ |>.trans cd)
    exact subset_union_right.trans (un.symm.subset.trans (union_subset ac bc))
  · exact Or.inl (identify un cd ac bd)
  · exact Or.inr (identify (un.trans (union_comm _ _)) ((inter_comm _ _).trans cd) ad bc)
  · exfalso
    apply notboth c d ci cd
    exact subset_union_left.trans (un.symm.subset.trans (union_subset ad bd))

/-- The two cells selected by the outer arc are selected by the same
inner arc if a third proper seam joins the complementary arcs.
The third seam distinguishes the cyclic order intrinsically. -/
theorem OuterSides.cells_of_matched_arcs
    {P C D : Set Y} {p q x y u v X Z : Y}
    (h : OuterSides P C D p q) (hc : Nonempty (C ≃ₜ Circle))
    (hd : Nonempty (D ≃ₜ Circle))
    (ec : Disjoint C P) (ed : Disjoint D P) (apart : Disjoint C D)
    (l : Path x u) (r : Path y v) (a b : Path x y) (c d : Path u v)
    (k : Path X Z)
    (li : Injective l) (ri : Injective r) (lr : Disjoint (range l) (range r))
    (lc : range l ∩ C = {x}) (rc : range r ∩ C = {y})
    (ld : range l ∩ D = {u}) (rd : range r ∩ D = {v})
    (rs : range l ∪ range r ⊆ C ∪ side C q)
    (ro : Disjoint (range l ∪ range r) (side D q))
    (ai : Injective a) (bi : Injective b) (ab : range a ∪ range b = C)
    (ab' : range a ∩ range b = {x,y})
    (ci : Injective c) (di : Injective d) (cd : range c ∪ range d = D)
    (cd' : range c ∩ range d = {u,v})
    (KX : X ∈ range b \ range a) (KZ : Z ∈ range d \ range c)
    (km : MapsTo k (Ioo 0 1) (betweenRegion C D p q \ (C ∪ D ∪ (range l ∪ range r))))
    (kd : Disjoint (range k) (range l ∪ range r)) :
    ∃ U V : Set Y, IsOpen U ∧ IsConnected U ∧ Nonempty (↥(frontier U) ≃ₜ Circle) ∧
      IsOpen V ∧ IsConnected V ∧ Nonempty (↥(frontier V) ≃ₜ Circle) ∧
      frontier U = (range l ∪ range r) ∪ (range a ∪ range c) ∧
      frontier V = (range l ∪ range r) ∪ (range b ∪ range d) ∧
      closure U ∩ closure V = range l ∪ range r ∧
      closure U ∪ closure V = betweenRegion C D p q := by
  obtain ⟨A,B,U,V,Ai,Bi,AB,uo,uc,uj,vo,vc,vj,fu,fv,meet,cov⟩ :=
    h.cells_of_prescribed_seams hc hd ec ed apart l r c d li ri lr lc rc ld rd rs ro ci di cd cd'
  have aiC : range A ⊆ C := subset_union_left.trans AB.subset
  have biC : range B ⊆ C := subset_union_right.trans AB.subset
  have AB' : range A ∩ range B = {x,y} := by
    refine Subset.antisymm ?_ ?_
    · intro z hz
      have hU : z ∈ closure U := (fu.symm.subset (Or.inr (Or.inl hz.1))).1
      have hV : z ∈ closure V := (fv.symm.subset (Or.inr (Or.inl hz.2))).1
      rcases meet.subset ⟨hU,hV⟩ with l'|r'
      · exact Or.inl (lc.subset ⟨l',aiC hz.1⟩)
      · exact Or.inr (rc.subset ⟨r',aiC hz.1⟩)
    · exact pair_subset_iff.mpr ⟨⟨⟨0,A.source⟩,⟨0,B.source⟩⟩,⟨⟨1,A.target⟩,⟨1,B.target⟩⟩⟩
  have ZV : Z ∈ closure V := (fv.symm.subset (Or.inr (Or.inr KZ.1))).1
  have ZnotU : Z ∉ closure U := fun m => disjoint_left.mp kd
    ⟨1,k.target⟩ (meet.subset ⟨m,ZV⟩)
  have kin : range k ⊆ closure U ∪ closure V := by
    rintro _ ⟨t,rfl⟩
    rw [cov]
    by_cases ht : t = 0
    · rw [ht,k.source]
      exact (h.region hc hd).2.2.1 (Or.inl (ab.subset (Or.inr KX.1)))
    by_cases ht' : t = 1
    · rw [ht',k.target]
      exact (h.region hc hd).2.2.1 (Or.inr (cd.subset (Or.inr KZ.1)))
    exact (km ⟨bot_lt_iff_ne_bot.mpr ht,lt_top_iff_ne_top.mpr ht'⟩).1
  have kV : range k ⊆ closure V := by
    intro z hz
    by_contra n
    obtain ⟨w,hw,hwu,hwv⟩ :=
      isPreconnected_closed_iff.mp (isPreconnected_range k.continuous)
        _ _ isClosed_closure isClosed_closure kin
        ⟨z,hz,(kin hz).resolve_right n⟩ ⟨Z,⟨1,k.target⟩,ZV⟩
    exact disjoint_left.mp kd hw (meet.subset ⟨hwu,hwv⟩)
  have XnotA : X ∉ range A := fun m => disjoint_left.mp kd ⟨0,k.source⟩
    (meet.subset ⟨(fu.symm.subset (Or.inr (Or.inl m))).1,kV ⟨0,k.source⟩⟩)
  rcases path_pair_unique A B a b Ai Bi ai bi (AB.trans ab.symm) AB' ab' with e|e
  · exact ⟨U,V,uo,uc,uj,vo,vc,vj,by rwa [e.1] at fu,by rwa [e.2] at fv,meet,cov⟩
  · exact (XnotA (e.1.symm ▸ KX.1)).elim

private theorem jordan_side_eq {W : Set Y} (wo : IsOpen W) (wc : IsConnected W) {w : Y} (hw : w ∈ W) :
    side (frontier W) w = W := by
  have sub : W ⊆ (frontier W)ᶜ := fun _ h b => b.2 (wo.interior_eq.symm ▸ h)
  refine Subset.antisymm ?_ (wc.isPreconnected.subset_connectedComponentIn hw sub)
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset wo
  · exact ⟨w,mem_connectedComponentIn (sub hw),hw⟩
  · rintro x ⟨hx,hs⟩
    by_contra n
    exact side_sub _ _ hs ⟨hx,by rwa [wo.interior_eq]⟩

theorem JordanFaces.insert_ray_count {F : Set (Set Y)} (hf : JordanFaces F)
    (a : I → Y) (ca : Continuous a) (ia : Injective a)
    (a0 : a 0 ∉ ⋃₀ F) (a1 : a 1 ∉ ⋃₀ F)
    (mid : MapsTo a (Ioo 0 1) (⋃₀ F)) :
    ∃ G, JordanFaces G ∧ (⋃ W ∈ G, closure W) = (⋃ W ∈ F, closure W) ∧
      ⋃₀ G = (⋃₀ F) \ range a ∧ G.ncard = F.ncard + 1 := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (show (0:I) < 1 from zero_lt_one)
  obtain ⟨W,hw,atw⟩ := mem_sUnion.mp (mid ht)
  obtain ⟨wo,wc,wj⟩ := hf.2.1 W hw
  have dis : Disjoint W (⋃₀ (F \ {W})) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨T,hT,m⟩ := mem_sUnion.mp hy
    exact disjoint_left.mp (hf.2.2 hw hT.1 (fun e => hT.2 e.symm)) hx m
  have un : W ∪ ⋃₀ (F \ {W}) = ⋃₀ F := by
    rw [← sUnion_insert,insert_sdiff_singleton,insert_eq_of_mem hw]
  have inside : a '' Ioo 0 1 ⊆ W :=
    (isPreconnected_Ioo.image a ca.continuousOn).subset_left_of_subset_union wo
      (isOpen_sUnion fun T (m : T ∈ F \ {W}) => (hf.2.1 T m.1).1) dis
      (un.symm ▸ mapsTo_iff_image_subset.mp mid) ⟨_,mem_image_of_mem a ht,atw⟩
  have cl : range a ⊆ closure W := by
    rintro _ ⟨s,rfl⟩
    apply closure_mono inside
    apply image_closure_subset_closure_image ca
    refine ⟨s,?_,rfl⟩
    rw [closure_Ioo (show (0:I) ≠ 1 from zero_ne_one)]
    exact ⟨unitInterval.nonneg s,unitInterval.le_one s⟩
  have endpt (s : I) (m : a s ∉ ⋃₀ F) : a s ∈ frontier W :=
    ⟨cl (mem_range_self s),fun u => m (mem_sUnion.mpr ⟨W,hw,interior_subset u⟩)⟩
  have z : a t ∈ (frontier W)ᶜ := fun n => n.2 (wo.interior_eq.symm ▸ atw)
  obtain ⟨L,R,k⟩ := sphere_crosscut wj z ca ia (endpt 0 a0) (endpt 1 a1)
    (fun s l r => by
      rw [jordan_side_eq wo wc atw]
      exact inside (mem_image_of_mem a (show s ∈ Ioo (0:I) 1 from ⟨l,r⟩)))
  have step := RefineFaces.step hw atw k (.stop _)
  obtain ⟨hg,cov⟩ := step.preserves hf
  have sideEq := jordan_side_eq wo wc atw
  have subL : L ⊆ W := fun _ hx => sideEq ▸ (k.cover.subset (Or.inl hx)).1
  have subR : R ⊆ W := fun _ hx => sideEq ▸ (k.cover.subset (Or.inr hx)).1
  have Lne : L ∉ F \ {W} := by
    intro h
    obtain ⟨x,hx⟩ := k.connected_left.nonempty
    exact disjoint_left.mp dis (subL hx) (mem_sUnion.mpr ⟨L,h,hx⟩)
  have Rne : R ∉ F \ {W} := by
    intro h
    obtain ⟨x,hx⟩ := k.connected_right.nonempty
    exact disjoint_left.mp dis (subR hx) (mem_sUnion.mpr ⟨R,h,hx⟩)
  have LR : L ≠ R := by
    intro e
    obtain ⟨x,hx⟩ := k.connected_left.nonempty
    exact disjoint_left.mp k.disjoint hx (e ▸ hx)
  refine ⟨_,hg,cov,?_,?_⟩
  swap
  · rw [Set.ncard_insert_of_notMem (by simpa using And.intro LR Lne) ((hf.1.sdiff (t := {W})).insert R),
        Set.ncard_insert_of_notMem Rne (hf.1.sdiff (t := {W})), Set.ncard_sdiff_singleton_of_mem hw]
    have pos : 0 < F.ncard := Set.ncard_pos hf.1 |>.mpr ⟨W,hw⟩
    omega
  have cv := k.cover
  rw [jordan_side_eq wo wc atw] at cv
  rw [sUnion_insert,sUnion_insert,← union_assoc,cv,← un]
  have away := dis.closure_left (isOpen_sUnion fun T (m : T ∈ F \ {W}) => (hf.2.1 T m.1).1)
  ext x
  constructor
  · rintro (⟨m,n⟩|m)
    · exact ⟨Or.inl m,n⟩
    exact ⟨Or.inr m,fun n => disjoint_left.mp away (cl n) m⟩
  · rintro ⟨m|m,n⟩
    · exact Or.inl ⟨m,n⟩
    exact Or.inr m

theorem JordanFaces.finite_rays_count {F : Set (Set Y)} (hf : JordanFaces F)
    {ι : Type} (a : ι → I → Y) (ca : ∀ i, Continuous (a i)) (ia : ∀ i, Injective (a i))
    (sep : ∀ i j, i ≠ j → Disjoint (range (a i)) (range (a j)))
    (a0 : ∀ i, a i 0 ∉ ⋃₀ F) (a1 : ∀ i, a i 1 ∉ ⋃₀ F)
    (mid : ∀ i, MapsTo (a i) (Ioo 0 1) (⋃₀ F)) (s : Finset ι) :
    ∃ G, JordanFaces G ∧ (⋃ W ∈ G, closure W) = (⋃ W ∈ F, closure W) ∧
      ⋃₀ G = (⋃₀ F) \ ⋃ i ∈ s, range (a i) ∧ G.ncard = F.ncard + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨F,hf,rfl,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨G,hg,cov,un,count⟩ := ih
    have m : MapsTo (a i) (Ioo 0 1) (⋃₀ G) := by
      rw [un]
      intro t ht
      refine ⟨mid i ht,?_⟩
      intro bad
      obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp bad
      exact disjoint_left.mp (sep i j (fun e => hi (e.symm ▸ hj))) (mem_range_self t) h
    obtain ⟨H,hh,ch,uh,num⟩ := hg.insert_ray_count (a i) (ca i) (ia i)
      (by rw [un]; exact fun h => a0 i h.1) (by rw [un]; exact fun h => a1 i h.1) m
    refine ⟨H,hh,ch.trans cov,?_,?_⟩
    swap
    · rw [num,count,Finset.card_insert_of_notMem hi,add_assoc]
    rw [uh,un,Finset.set_biUnion_insert,sdiff_sdiff_left,union_comm]

theorem OuterSides.finite_jordan_partition_count {P C D : Set Y} {p q : Y} (h : OuterSides P C D p q) (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (ec : Disjoint C P) (ed : Disjoint D P) (apart : Disjoint C D)
    {x y u v : Y} (l : Path x u) (r : Path y v) (c d : Path u v)
    (li : Injective l) (ri : Injective r) (lr : Disjoint (range l) (range r))
    (lc : range l ∩ C = {x}) (rc : range r ∩ C = {y})
    (ld : range l ∩ D = {u}) (rd : range r ∩ D = {v})
    (rs : range l ∪ range r ⊆ C ∪ side C q)
    (ro : Disjoint (range l ∪ range r) (side D q))
    (ci : Injective c) (di : Injective d) (cd : range c ∪ range d = D)
    (ij : range c ∩ range d = {u,v})
    {ι : Type} [Fintype ι] (a : ι → I → Y)
    (ca : ∀ i, Continuous (a i)) (ia : ∀ i, Injective (a i))
    (sep : ∀ i j, i ≠ j → Disjoint (range (a i)) (range (a j)))
    (a0 : ∀ i, a i 0 ∈ C) (a1 : ∀ i, a i 1 ∈ D)
    (mid : ∀ i, MapsTo (a i) (Ioo 0 1)
      (betweenRegion C D p q \ (C ∪ D ∪ (range l ∪ range r)))) :
    ∃ G, JordanFaces G ∧ (⋃ W ∈ G, closure W) = betweenRegion C D p q ∧
      ⋃₀ G = betweenRegion C D p q \ (C ∪ D ∪ (range l ∪ range r) ∪ ⋃ i, range (a i)) ∧ G.ncard = Fintype.card ι + 2 := by
  classical
  obtain ⟨b,e,U,V,_,_,be,uo,uc,uj,vo,vc,vj,fu,fv,meet,cov⟩ :=
    h.cells_of_prescribed_seams hc hd ec ed apart l r c d li ri lr lc rc ld rd rs ro ci di cd ij
  have uv : Disjoint U V := by
    refine disjoint_left.mpr fun w hu hv => ?_
    have m := meet.subset ⟨subset_closure hu,subset_closure hv⟩
    exact (fu.symm.subset (Or.inl m)).2 (uo.interior_eq.symm ▸ hu)
  have hf : JordanFaces {U,V} := by
    refine ⟨by simp,?_,?_⟩
    · rintro W (rfl|rfl)
      · exact ⟨uo,uc,uj⟩
      · exact ⟨vo,vc,vj⟩
    · rintro W (rfl|rfl) T (rfl|rfl) n
      · exact (n rfl).elim
      · exact uv
      · exact uv.symm
      · exact (n rfl).elim
  have edges : frontier U ∪ frontier V = C ∪ D ∪ (range l ∪ range r) := by
    rw [fu,fv,← be,← cd]
    exact Set.ext fun x => by simp only [mem_union]; tauto
  have un : ⋃₀ ({U,V} : Set (Set Y)) =
      betweenRegion C D p q \ (C ∪ D ∪ (range l ∪ range r)) := by
    rw [sUnion_insert,sUnion_singleton,← cov,← edges]
    have d := uv.closure_left vo
    have e' := uv.symm.closure_left uo
    ext w
    simp only [frontier,uo.interior_eq,vo.interior_eq,mem_union,mem_sdiff]
    have p1 := @disjoint_left.mp d w
    have p2 := @disjoint_left.mp e' w
    have p3 : w ∈ U → w ∈ closure U := fun m => subset_closure m
    have p4 : w ∈ V → w ∈ closure V := fun m => subset_closure m
    tauto
  obtain ⟨G,hg,cg,ug,count⟩ := hf.finite_rays_count a ca ia sep
    (fun i => by rw [un]; exact fun m => m.2 (Or.inl (Or.inl (a0 i))))
    (fun i => by rw [un]; exact fun m => m.2 (Or.inl (Or.inr (a1 i))))
    (fun i => by rw [un]; exact mid i) Finset.univ
  have uvne : U ≠ V := by
    intro eq
    obtain ⟨x,hx⟩ := uc.nonempty
    exact disjoint_left.mp uv hx (eq ▸ hx)
  refine ⟨G,hg,?_,?_,?_⟩
  · simpa using cg.trans (by simpa using cov : (⋃ W ∈ ({U,V} : Set (Set Y)), closure W) = _)
  · rw [ug,un,sdiff_sdiff_left]
    simp
  · rw [count,Finset.card_univ,Set.ncard_pair uvne]
    omega

/-- The data of a cyclic mesh on the two boundary circles, before filling
the faces. Every other seam meets the complementary arcs. In particular,
the designated endpoints are adjacent on both boundaries. -/
structure AnnularMesh {X : Type} [TopologicalSpace X] (ι : Type) (C D : Set X) where
  x : ι → X
  y : ι → X
  next : ι → ι
  next_ne : ∀ i, next i ≠ i
  seam : ∀ i, Path (x i) (y i)
  inner : ∀ i, Path (x i) (x (next i))
  innerOther : ∀ i, Path (x i) (x (next i))
  outer : ∀ i, Path (y i) (y (next i))
  outerOther : ∀ i, Path (y i) (y (next i))
  si : ∀ i, Injective (seam i)
  sep : ∀ i j, i ≠ j → Disjoint (range (seam i)) (range (seam j))
  sc : ∀ i, range (seam i) ∩ C = {x i}
  sd : ∀ i, range (seam i) ∩ D = {y i}
  ai : ∀ i, Injective (inner i) ∧ Injective (innerOther i)
  bi : ∀ i, Injective (outer i) ∧ Injective (outerOther i)
  ac : ∀ i, range (inner i) ∪ range (innerOther i) = C
  bc : ∀ i, range (outer i) ∪ range (outerOther i) = D
  am : ∀ i, range (inner i) ∩ range (innerOther i) = {x i,x (next i)}
  bm : ∀ i, range (outer i) ∩ range (outerOther i) = {y i,y (next i)}
  restA : ∀ i j, j ≠ i → j ≠ next i → x j ∈ range (innerOther i) \ range (inner i)
  restB : ∀ i j, j ≠ i → j ≠ next i → y j ∈ range (outerOther i) \ range (outer i)
  third : ∀ i, ∃ j, j ≠ i ∧ j ≠ next i
  distinct : ∀ i j, i ≠ j → ∃ z ∈ range (outer i), z ∉ range (outer j)

/-- The exact boundary graph of the sector indexed by i. -/
def AnnularMesh.edges {X : Type} [TopologicalSpace X] {ι : Type} {C D : Set X} (M : AnnularMesh ι C D) (i : ι) : Set X :=
  (range (M.seam i) ∪ range (M.seam (M.next i))) ∪ (range (M.inner i) ∪ range (M.outer i))


/-- Carry the abstract mesh across a continuous embedding of a containing
closed disk. It suffices that the map be injective and continuous there. -/
def AnnularMesh.map {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {ι : Type} {C D A : Set X} (M : AnnularMesh ι C D) (f : X → Z)
    (cf : ContinuousOn f A) (fi : InjOn f A) (cA : C ⊆ A) (dA : D ⊆ A)
    (sA : ∀ i, range (M.seam i) ⊆ A) :
    AnnularMesh ι (f '' C) (f '' D) := by
  let mapPath {x y : X} (p : Path x y) (sub : range p ⊆ A) : Path (f x) (f y) :=
    ⟨⟨f ∘ p,cf.comp_continuous p.continuous (fun t => sub (mem_range_self t))⟩,
      congrArg f p.source,congrArg f p.target⟩
  have mrange {x y : X} (p : Path x y) (sub : range p ⊆ A) :
      range (mapPath p sub) = f '' range p := range_comp f p
  have mi {x y : X} (p : Path x y) (sub : range p ⊆ A) (pi : Injective p) :
      Injective (mapPath p sub) := fun _ _ eq => pi (fi (sub (mem_range_self _)) (sub (mem_range_self _)) eq)
  have asub (i : ι) : range (M.inner i) ⊆ A := subset_union_left.trans ((M.ac i).subset.trans cA)
  have asub' (i : ι) : range (M.innerOther i) ⊆ A := subset_union_right.trans ((M.ac i).subset.trans cA)
  have bsub (i : ι) : range (M.outer i) ⊆ A := subset_union_left.trans ((M.bc i).subset.trans dA)
  have bsub' (i : ι) : range (M.outerOther i) ⊆ A := subset_union_right.trans ((M.bc i).subset.trans dA)
  have inter {U V : Set X} (u : U ⊆ A) (v : V ⊆ A) : f '' (U ∩ V) = f '' U ∩ f '' V := by
    refine Subset.antisymm (image_inter_subset _ _ _) ?_
    rintro z ⟨⟨x,hx,rfl⟩,y,hy,e⟩
    exact ⟨x,⟨hx,(fi (v hy) (u hx) e) ▸ hy⟩,rfl⟩
  refine {
    x := f ∘ M.x
    y := f ∘ M.y
    next := M.next
    next_ne := M.next_ne
    seam := fun i => mapPath (M.seam i) (sA i)
    inner := fun i => mapPath (M.inner i) (asub i)
    innerOther := fun i => mapPath (M.innerOther i) (asub' i)
    outer := fun i => mapPath (M.outer i) (bsub i)
    outerOther := fun i => mapPath (M.outerOther i) (bsub' i)
    si := fun i => mi _ (sA i) (M.si i)
    sep := ?_
    sc := ?_
    sd := ?_
    ai := fun i => ⟨mi _ (asub i) (M.ai i).1,mi _ (asub' i) (M.ai i).2⟩
    bi := fun i => ⟨mi _ (bsub i) (M.bi i).1,mi _ (bsub' i) (M.bi i).2⟩
    ac := ?_
    bc := ?_
    am := ?_
    bm := ?_
    restA := ?_
    restB := ?_
    third := M.third
    distinct := ?_ }
  · intro i j ne
    rw [mrange _ (sA i),mrange _ (sA j)]
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact disjoint_left.mp (M.sep _ _ ne) hx ((fi (sA j hy) (sA i hx) e) ▸ hy)
  · intro i
    rw [mrange _ (sA i),← inter (sA i) cA,M.sc,image_singleton]
    rfl
  · intro i
    rw [mrange _ (sA i),← inter (sA i) dA,M.sd,image_singleton]
    rfl
  · intro i
    rw [mrange _ (asub i),mrange _ (asub' i),← image_union,M.ac]
  · intro i
    rw [mrange _ (bsub i),mrange _ (bsub' i),← image_union,M.bc]
  · intro i
    rw [mrange _ (asub i),mrange _ (asub' i),← inter (asub i) (asub' i),M.am,image_pair]
    rfl
  · intro i
    rw [mrange _ (bsub i),mrange _ (bsub' i),← inter (bsub i) (bsub' i),M.bm,image_pair]
    rfl
  · intro i j ji jn
    rw [mem_sdiff,mrange _ (asub' i),mrange _ (asub i)]
    have h := M.restA i j ji jn
    refine ⟨mem_image_of_mem f h.1,?_⟩
    rintro ⟨z,hz,e⟩
    exact h.2 ((fi (asub i hz) (asub' i h.1) e) ▸ hz)
  · intro i j ji jn
    rw [mem_sdiff,mrange _ (bsub' i),mrange _ (bsub i)]
    have h := M.restB i j ji jn
    refine ⟨mem_image_of_mem f h.1,?_⟩
    rintro ⟨z,hz,e⟩
    exact h.2 ((fi (bsub i hz) (bsub' i h.1) e) ▸ hz)
  · intro i j ne
    obtain ⟨z,hz,hn⟩ := M.distinct i j ne
    rw [mrange _ (bsub i),mrange _ (bsub j)]
    refine ⟨f z,mem_image_of_mem f hz,?_⟩
    rintro ⟨w,hw,e⟩
    exact hn ((fi (bsub j hw) (bsub i hz) e) ▸ hw)

theorem AnnularMesh.map_edges {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {ι : Type} {C D A : Set X} (M : AnnularMesh ι C D) (f : X → Z)
    (cf : ContinuousOn f A) (fi : InjOn f A) (cA : C ⊆ A) (dA : D ⊆ A)
    (sA : ∀ i, range (M.seam i) ⊆ A) (i : ι) :
    (M.map f cf fi cA dA sA).edges i = f '' M.edges i := by
  change range (f ∘ M.seam i) ∪ range (f ∘ M.seam (M.next i)) ∪
    (range (f ∘ M.inner i) ∪ range (f ∘ M.outer i)) = f '' M.edges i
  simp only [AnnularMesh.edges,range_comp,image_union]

theorem AnnularMesh.cells {ι : Type} [Fintype ι] [Nonempty ι]
    {C D P : Set Y} {p q : Y} (M : AnnularMesh ι C D)
    (h : OuterSides P C D p q) (hc : Nonempty (C ≃ₜ Circle))
    (hd : Nonempty (D ≃ₜ Circle)) (ec : Disjoint C P) (ed : Disjoint D P)
    (apart : Disjoint C D)
    (rs : ∀ i, range (M.seam i) ⊆ C ∪ side C q)
    (ro : ∀ i, Disjoint (range (M.seam i)) (side D q))
    (mid : ∀ i, MapsTo (M.seam i) (Ioo 0 1) (betweenRegion C D p q \ (C ∪ D))) :
    ∃ W : ι → Set Y, Injective W ∧ JordanFaces (range W) ∧
      (∀ i, frontier (W i) = M.edges i) ∧
      (⋃ i, closure (W i)) = betweenRegion C D p q := by
  classical
  let R := betweenRegion C D p q
  let K := C ∪ D ∪ ⋃ i, range (M.seam i)
  have choices (i : ι) : ∃ U V : Set Y,
      IsOpen U ∧ IsConnected U ∧ Nonempty (↥(frontier U) ≃ₜ Circle) ∧
      IsOpen V ∧ IsConnected V ∧ Nonempty (↥(frontier V) ≃ₜ Circle) ∧
      frontier U = M.edges i ∧
      frontier V = (range (M.seam i) ∪ range (M.seam (M.next i))) ∪
        (range (M.innerOther i) ∪ range (M.outerOther i)) ∧
      closure U ∩ closure V = range (M.seam i) ∪ range (M.seam (M.next i)) ∧
      closure U ∪ closure V = R := by
    obtain ⟨j,ji,jn⟩ := M.third i
    exact h.cells_of_matched_arcs hc hd ec ed apart _ _ _ _ _ _ (M.seam j)
      (M.si i) (M.si _) (M.sep _ _ (M.next_ne i).symm)
      (M.sc i) (M.sc _) (M.sd i) (M.sd _) (union_subset (rs i) (rs _))
      (disjoint_union_left.mpr ⟨ro i,ro _⟩)
      (M.ai i).1 (M.ai i).2 (M.ac i) (M.am i)
      (M.bi i).1 (M.bi i).2 (M.bc i) (M.bm i) (M.restA i j ji jn) (M.restB i j ji jn)
      (fun t ht => ⟨(mid j ht).1,fun m => m.elim (mid j ht).2
        (fun b => b.elim (disjoint_left.mp (M.sep j i ji) (mem_range_self t))
          (disjoint_left.mp (M.sep j _ jn) (mem_range_self t)))⟩)
      (disjoint_union_right.mpr ⟨M.sep _ _ ji,M.sep _ _ jn⟩)
  choose U V uo uc uj vo vc vj fu fv meet cov using choices
  have dis (i : ι) : Disjoint (U i) (V i) := by
    refine disjoint_left.mpr fun z hu hv => ?_
    exact (fu i |>.symm.subset (Or.inl (meet i |>.subset ⟨subset_closure hu,subset_closure hv⟩))).2
      ((uo i).interior_eq.symm ▸ hu)
  have unionedges (i : ι) :
      frontier (U i) ∪ frontier (V i) = C ∪ D ∪ (range (M.seam i) ∪ range (M.seam (M.next i))) := by
    rw [fu i,fv i,AnnularMesh.edges]
    ext z
    have ma := Set.ext_iff.mp (M.ac i) z
    have mb := Set.ext_iff.mp (M.bc i) z
    simp only [mem_union] at *
    tauto
  have openunion (i : ι) :
      U i ∪ V i = R \ (C ∪ D ∪ (range (M.seam i) ∪ range (M.seam (M.next i)))) := by
    rw [← cov i,← unionedges i]
    have d := (dis i).closure_left (vo i)
    have e := (dis i).symm.closure_left (uo i)
    ext z
    simp only [frontier,(uo i).interior_eq,(vo i).interior_eq,mem_union,mem_sdiff]
    have p1 := @disjoint_left.mp d z
    have p2 := @disjoint_left.mp e z
    have p3 : z ∈ U i → z ∈ closure (U i) := fun m => subset_closure m
    have p4 : z ∈ V i → z ∈ closure (V i) := fun m => subset_closure m
    tauto
  have seamR (j : ι) : range (M.seam j) ⊆ R := by
    rintro _ ⟨t,rfl⟩
    by_cases t0 : t = 0
    · rw [t0,(M.seam j).source]
      exact (h.region hc hd).2.2.1 (Or.inl ((M.sc j).symm.subset rfl).2)
    by_cases t1 : t = 1
    · rw [t1,(M.seam j).target]
      exact (h.region hc hd).2.2.1 (Or.inr ((M.sd j).symm.subset rfl).2)
    exact (mid j ⟨bot_lt_iff_ne_bot.mpr t0,lt_top_iff_ne_top.mpr t1⟩).1
  have rest (i j : ι) (ji : j ≠ i) (jn : j ≠ M.next i) :
      range (M.seam j) ⊆ closure (V i) := by
    have incl : range (M.seam j) ⊆ closure (U i) ∪ closure (V i) := (cov i).symm ▸ seamR j
    intro x hx
    by_contra hn
    obtain ⟨z,hz,zu,zv⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_range (M.seam j).continuous) _ _ isClosed_closure isClosed_closure incl
      ⟨x,hx,(incl hx).resolve_right hn⟩
      ⟨M.y j,⟨1,(M.seam j).target⟩,
        (fv i |>.symm.subset (Or.inr (Or.inr (M.restB i j ji jn).1))).1⟩
    exact (meet i |>.subset ⟨zu,zv⟩).elim (disjoint_left.mp (M.sep j i ji) hz)
      (disjoint_left.mp (M.sep j _ jn) hz)
  have usub (i : ι) : U i ⊆ R \ K := by
    intro z hz
    have m := (openunion i).subset (Or.inl hz)
    refine ⟨m.1,?_⟩
    rintro (d|d)
    · exact m.2 (Or.inl d)
    obtain ⟨j,hj⟩ := mem_iUnion.mp d
    by_cases ji : j = i
    · exact m.2 (Or.inr (Or.inl (ji ▸ hj)))
    by_cases jn : j = M.next i
    · exact m.2 (Or.inr (Or.inr (jn ▸ hj)))
    exact disjoint_left.mp ((dis i).closure_right (uo i)) hz (rest i j ji jn hj)
  let i₀ : ι := Classical.choice inferInstance
  have nn : M.next i₀ ≠ i₀ := M.next_ne i₀
  let s : Finset ι := (Finset.univ.erase i₀).erase (M.next i₀)
  have initial : JordanFaces {U i₀,V i₀} := by
    refine ⟨by simp,?_,?_⟩
    · rintro W (rfl|rfl)
      · exact ⟨uo _,uc _,uj _⟩
      · exact ⟨vo _,vc _,vj _⟩
    · rintro A (rfl|rfl) B (rfl|rfl) n
      · exact (n rfl).elim
      · exact dis _
      · exact (dis _).symm
      · exact (n rfl).elim
  have intUnion : ⋃₀ ({U i₀,V i₀} : Set (Set Y)) =
      R \ (C ∪ D ∪ (range (M.seam i₀) ∪ range (M.seam (M.next i₀)))) := by
    simpa using openunion i₀
  have end0 (i : ι) : M.seam i 0 ∉ ⋃₀ ({U i₀,V i₀} : Set (Set Y)) := by
    rw [intUnion,(M.seam i).source]
    exact fun h => h.2 (Or.inl (Or.inl ((M.sc i).symm.subset rfl).2))
  have end1 (i : ι) : M.seam i 1 ∉ ⋃₀ ({U i₀,V i₀} : Set (Set Y)) := by
    rw [intUnion,(M.seam i).target]
    exact fun h => h.2 (Or.inl (Or.inr ((M.sd i).symm.subset rfl).2))
  -- Use all remaining seams, as a subtype so that the two initially
  -- chosen seams cannot occur among the newly inserted ones.
  let J := {j : ι // j ∈ s}
  have ji (j : J) : j.val ≠ i₀ ∧ j.val ≠ M.next i₀ := by
    have hj : j.val ∈ (Finset.univ.erase i₀).erase (M.next i₀) := j.property
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,(Finset.mem_erase.mp hj).1⟩
  have proper (j : J) : MapsTo (M.seam j.val) (Ioo 0 1) (⋃₀ ({U i₀,V i₀} : Set (Set Y))) := by
    rw [intUnion]
    intro t ht
    refine ⟨(mid j.val ht).1,?_⟩
    rintro (m|m|m)
    · exact (mid j.val ht).2 m
    · exact disjoint_left.mp (M.sep _ _ (ji j).1) (mem_range_self t) m
    · exact disjoint_left.mp (M.sep _ _ (ji j).2) (mem_range_self t) m
  obtain ⟨G,hG,Gcov,Gun,Gcount⟩ := initial.finite_rays_count
    (fun j : J => M.seam j.val) (fun j => (M.seam j.val).continuous)
    (fun j => M.si j.val) (fun j k ne => M.sep _ _ (fun e => ne (Subtype.ext e)))
    (fun j => end0 j.val) (fun j => end1 j.val) proper Finset.univ
  have unionG : ⋃₀ G = R \ K := by
    rw [Gun,intUnion,sdiff_sdiff_left]
    unfold K
    congr 1
    ext z
    simp only [mem_union,mem_iUnion,Finset.mem_univ,exists_const]
    constructor
    · rintro ((m|m|m)|⟨j,m⟩)
      · exact Or.inl m
      · exact Or.inr ⟨i₀,m⟩
      · exact Or.inr ⟨M.next i₀,m⟩
      · exact Or.inr ⟨j.val,m⟩
    · rintro (m|⟨j,m⟩)
      · exact Or.inl (Or.inl m)
      by_cases e : j = i₀
      · exact Or.inl (Or.inr (Or.inl (e ▸ m)))
      by_cases e' : j = M.next i₀
      · exact Or.inl (Or.inr (Or.inr (e' ▸ m)))
      exact Or.inr ⟨⟨j,by simp [s,e,e']⟩,m⟩
  have Uin (i : ι) : U i ∈ G := by
    obtain ⟨z,hz⟩ := (uc i).nonempty
    have zm : z ∈ ⋃₀ G := unionG.symm ▸ usub i hz
    obtain ⟨W,hW,zw⟩ := mem_sUnion.mp zm
    have sameSide : U i ⊆ W := by
      refine (uc i).isPreconnected.subset_left_of_subset_union (hG.2.1 W hW).1
        (isOpen_sUnion fun T (ht : T ∈ G \ {W}) => (hG.2.1 T ht.1).1) ?_ ?_ ⟨z,hz,zw⟩
      · refine disjoint_left.mpr ?_
        intro z hzw zother
        obtain ⟨T,ht,hzt⟩ := mem_sUnion.mp zother
        exact disjoint_left.mp (hG.2.2 hW ht.1 (fun e => ht.2 e.symm)) hzw hzt
      · rw [← sUnion_insert,insert_sdiff_singleton,insert_eq_of_mem hW,unionG]
        exact usub i
    have bd : frontier (U i) ⊆ K := by
      rw [fu i,AnnularMesh.edges]
      rintro z ((m|m)|m|m)
      · exact Or.inr (mem_iUnion.mpr ⟨i,m⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨M.next i,m⟩)
      · exact Or.inl (Or.inl ((M.ac i).subset (Or.inl m)))
      · exact Or.inl (Or.inr ((M.bc i).subset (Or.inl m)))
    have otherSide : W ⊆ U i := by
      apply (hG.2.1 W hW).2.1.isPreconnected.subset_left_of_subset_union
        (uo i) isClosed_closure.isOpen_compl
        (disjoint_left.mpr fun _ a b => b (subset_closure a)) _ ⟨z,zw,hz⟩
      intro t ht
      by_cases m : t ∈ closure (U i)
      · left
        by_contra n
        exact (unionG ▸ mem_sUnion.mpr ⟨W,hW,ht⟩ : t ∈ R \ K).2
          (bd ⟨m,fun u => n (interior_subset u)⟩)
      · exact Or.inr m
    exact (Subset.antisymm sameSide otherSide).symm ▸ hW
  have inj : Injective U := by
    intro i j eq
    by_contra ne
    obtain ⟨z,hz,nz⟩ := M.distinct i j ne
    have dz : z ∈ D := (M.bc i).subset (Or.inl hz)
    have bz : z ∈ frontier (U j) := eq ▸ (fu i |>.symm.subset (Or.inr (Or.inr hz)))
    rcases (fu j).subset bz with m|m|m
    · rcases m with l|r
      · have e := (M.sd j).subset ⟨l,dz⟩
        exact nz (e.symm ▸ ⟨0,(M.outer j).source⟩)
      · have e := (M.sd (M.next j)).subset ⟨r,dz⟩
        exact nz (e.symm ▸ ⟨1,(M.outer j).target⟩)
    · exact disjoint_left.mp apart ((M.ac j).subset (Or.inl m)) dz
    · exact nz m
  have count : G.ncard = Fintype.card ι := by
    have uvne : U i₀ ≠ V i₀ := by
      intro e
      obtain ⟨z,hz⟩ := (uc i₀).nonempty
      exact disjoint_left.mp (dis i₀) hz (e ▸ hz)
    rw [Gcount,Set.ncard_pair uvne,Finset.card_univ,Fintype.card_coe,show s.card = Fintype.card ι - 1 - 1 from by
      dsimp [s]
      rw [Finset.card_erase_of_mem (by simp [nn]),Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]]
    have c : 1 < Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨_,_,nn⟩
    omega
  have rangeEq : range U = G :=
    Set.eq_of_subset_of_ncard_le (by rintro _ ⟨i,rfl⟩; exact Uin i)
      (by rw [count,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]) hG.1
  refine ⟨U,inj,rangeEq.symm ▸ hG,fu,?_⟩
  rw [← rangeEq] at Gcov
  simpa [biUnion_range] using Gcov.trans (by simpa using cov i₀)

end Surface.Annulus
end
