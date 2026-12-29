/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Curves.ArcParameters
public import Foundations.SurfaceTopology.Annulus.AnnulusRays
public import Foundations.SurfaceTopology.Bigon.ReturnCap

@[expose] public section
open Surface.Separation Surface.Curves
/-! # Cutting the region between two circles into two Jordan disks

Use two radial crosscuts and one of the arcs on the second circle as
a single crosscut in the first disk. In the component containing the
second exterior, the complementary arc is again a crosscut. The exterior
itself is exactly one of the resulting disks.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Annulus
open Pants

variable {C D U V R A B P : Set Y} {p q x y z : Y}

private theorem chain_inj {a : Path x y} {b : Path y z}
    (ia : Injective a) (ib : Injective b)
    (meet : ∀ w ∈ range a, w ∈ range b → w = y) :
    Injective (a.trans b) := by
  intro t s eq
  rw [Path.trans_apply,Path.trans_apply] at eq
  split_ifs at eq with h k j
  · have e := congrArg Subtype.val (ia eq)
    dsimp at e
    exact Subtype.ext (by linarith)
  · exfalso
    have m := ib ((meet _ ⟨_,eq⟩ (mem_range_self _)).trans b.source.symm)
    have e := congrArg Subtype.val m
    change 2 * s.val - 1 = 0 at e
    linarith
  · exfalso
    have m := ib ((meet _ ⟨_,eq.symm⟩ (mem_range_self _)).trans b.source.symm)
    have e := congrArg Subtype.val m
    change 2 * t.val - 1 = 0 at e
    linarith
  · have e := congrArg Subtype.val (ib eq)
    dsimp at e
    exact Subtype.ext (by linarith)

/-- The two complementary closed arcs of a Jordan circle. -/
theorem jordan_paths (hd : Nonempty (D ≃ₜ Circle)) (hx : x ∈ D) (hy : y ∈ D)
    (ne : x ≠ y) :
    ∃ a b : Path x y, Injective a ∧ Injective b ∧ range a ∪ range b = D ∧
      range a ∩ range b = {x,y} := by
  let u : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let K := u '' Metric.sphere (0:ℂ) 1
  let e : D ≃ₜ K := hd.some.trans (u.image _)
  let a := e ⟨x,hx⟩
  let b := e ⟨y,hy⟩
  have h : a.val ≠ b.val := fun m => ne (congrArg Subtype.val (e.injective (Subtype.ext m)))
  have hj := plane_jordan (C := K) ⟨e.symm.trans hd.some⟩
  obtain ⟨L,M,cut⟩ := Schoenflies.exists_isCutPair hj a.property b.property h
  let f : K → Y := Subtype.val ∘ e.symm
  have fi : Injective f := Subtype.val_injective.comp e.symm.injective
  have cf : Continuous f := continuous_subtypeVal.comp e.symm.continuous
  have l : f a = x := congrArg Subtype.val (e.symm_apply_apply _)
  have r : f b = y := congrArg Subtype.val (e.symm_apply_apply _)
  have make {T} (ht : Schoenflies.IsArcBetween T a.val b.val) (sub : T ⊆ K) :
      ∃ p : Path x y, Injective p ∧ range p = f '' (Subtype.val ⁻¹' T) := by
    obtain ⟨g,cg,ig,rg,gl,gr⟩ := ht
    let k (t : I) : K := ⟨g t.val,sub (rg.subset ⟨_,t.property,rfl⟩)⟩
    have ck : Continuous k := (cg.comp_continuous continuous_subtypeVal
      (fun t : I => t.property)).subtype_mk _
    have ki : Injective k := fun s t eq => Subtype.ext
      (ig s.property t.property (congrArg Subtype.val eq))
    let p : Path x y := ⟨⟨f ∘ k,cf.comp ck⟩,
      (congrArg f (show k 0 = a from Subtype.ext gl)).trans l,
      (congrArg f (show k 1 = b from Subtype.ext gr)).trans r⟩
    refine ⟨p,fi.comp ki,?_⟩
    change range (f ∘ k) = _
    rw [range_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact rg.subset ⟨_,t.property,rfl⟩
    · intro m
      obtain ⟨s,hs,eq⟩ := rg.symm.subset m
      exact ⟨⟨s,hs⟩,Subtype.ext eq⟩
  obtain ⟨g,ig,rg⟩ := make cut.fst cut.fst_subset
  obtain ⟨j,ij,rj⟩ := make cut.snd cut.snd_subset
  refine ⟨g,j,ig,ij,?_,?_⟩
  · rw [rg,rj,← image_union,← preimage_union,cut.union_eq]
    ext z
    constructor
    · rintro ⟨t,_,rfl⟩
      exact (e.symm t).property
    · intro m
      exact ⟨e ⟨z,m⟩,(e _).property,congrArg Subtype.val (e.symm_apply_apply _)⟩
  · rw [rg,rj,← image_inter fi,← preimage_inter,cut.inter_eq]
    have pp : Subtype.val ⁻¹' ({a.val,b.val} : Set Schoenflies.Plane) = ({a,b} : Set K) := by
      ext t
      simp only [mem_preimage,mem_insert_iff,mem_singleton_iff,Subtype.val_inj]
    rw [pp,image_pair,l,r]

theorem closed_arc_choice {E : Set Y} (cut : SphereCut C p E U V)
    (a : Path x y) (ia : Injective a) (sub : range a ⊆ C) (ends : E ∩ C = {x,y}) :
    range a ⊆ frontier U ∨ range a ⊆ frontier V := by
  let M := a '' Ioo 0 1
  have mc : IsPreconnected M := isPreconnected_Ioo.image a a.continuous.continuousOn
  obtain ⟨w,hw⟩ := exists_between (zero_lt_one : (0:I)<1)
  have non : M.Nonempty := ⟨_,w,hw,rfl⟩
  have off : Disjoint M E := by
    apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ m
    rcases ends.subset ⟨m,sub (mem_range_self t)⟩ with l|r
    · exact ht.1.ne' (ia (l.trans a.source.symm))
    · exact ht.2.ne (ia (r.trans a.target.symm))
  have cover : M ⊆ frontier U ∪ frontier V :=
    (image_subset_range _ _).trans (sub.trans (subset_union_left.trans cut.edges.symm.subset))
  have lift {S T : Set Y} (h : SphereCut C p E S T) (m : (M ∩ frontier S).Nonempty) :
      range a ⊆ frontier S := by
    intro t ht
    obtain ⟨s,rfl⟩ := ht
    by_cases i : s = 0 ∨ s = 1
    · have e : a s ∈ E ∩ C := ends.symm.subset (i.elim (fun e => Or.inl ((congrArg a e).trans a.source)) (fun e => Or.inr ((congrArg a e).trans a.target)))
      exact (h.seam.symm.subset e.1).1
    have mm : a s ∈ M := ⟨s,⟨bot_lt_iff_ne_bot.mpr (not_or.mp i).1,
      lt_top_iff_ne_top.mpr (not_or.mp i).2⟩,rfl⟩
    by_contra no
    have cov : M ⊆ frontier S ∪ frontier T :=
      (image_subset_range _ _).trans (sub.trans (subset_union_left.trans h.edges.symm.subset))
    obtain ⟨z,hz,l,r⟩ := isPreconnected_closed_iff.mp mc _ _ isClosed_frontier
      isClosed_frontier cov m ⟨_,mm,(cov mm).resolve_left no⟩
    exact disjoint_left.mp off hz (h.seam.subset ⟨l,r⟩)
  obtain ⟨t,ht⟩ := non
  rcases cover ht with i|i
  · exact Or.inl (lift cut ⟨t,ht,i⟩)
  · exact Or.inr (lift cut.swap ⟨t,ht,i⟩)

theorem _root_.Surface.Separation.SphereCut.choose_edges {α : I → Y} (cut : SphereCut C p (range α) U V)
    (hc : Nonempty (C ≃ₜ Circle)) (ca : Continuous α) (ia : Injective α)
    (ends : range α ∩ C = {x,y}) (xy : x ≠ y) :
    ∃ a b : Path x y, Injective a ∧ Injective b ∧ range a ∪ range b = C ∧
      frontier U = range α ∪ range a ∧ frontier V = range α ∪ range b := by
  obtain ⟨a,b,ai,bi,c,ab⟩ := jordan_paths hc (ends.symm.subset (Or.inl rfl)).2
    (ends.symm.subset (Or.inr rfl)).2 xy
  have has {S T : Set Y} (h : SphereCut C p (range α) S T) : ¬ frontier S ⊆ range α := by
    intro m
    have cl := (jordan_arc_complement h.circle_left ca ia
      (h.seam.symm.subset.trans inter_subset_left)).2
    have top : α 0 ∈ closure (frontier S \ range α) := by
      rw [cl]
      exact ⟨(h.seam.symm.subset (mem_range_self _)).1,fun n => n.2 (Or.inl rfl)⟩
    rw [sdiff_eq_empty.mpr m,closure_empty] at top
    exact top
  have both {S T : Set Y} (h : SphereCut C p (range α) S T) (ct : C ⊆ frontier T) : False := by
    apply has h
    intro z m
    exact h.seam.subset ⟨m,(h.edges.subset (Or.inl m)).elim (@ct z)
      (fun i => (h.seam.symm.subset i).2)⟩
  have eq {S T X Z : Set Y} (h : SphereCut C p (range α) S T) (un : X ∪ Z = C)
      (xs : X ⊆ frontier S) (zt : Z ⊆ frontier T) :
      frontier S = range α ∪ X := by
    refine Set.Subset.antisymm ?_ (union_subset (h.seam.symm.subset.trans inter_subset_left) xs)
    intro z m
    rcases h.edges.subset (Or.inl m) with i|i
    · rcases un.symm.subset i with n|n
      · exact Or.inr n
      · exact Or.inl (h.seam.subset ⟨m,zt n⟩)
    exact Or.inl i
  have c' := (union_comm _ _).trans c
  rcases closed_arc_choice cut a ai (subset_union_left.trans c.subset) ends with i|i <;>
    rcases closed_arc_choice cut b bi (subset_union_right.trans c.subset) ends with j|j
  · exact (both cut.swap (c.symm.subset.trans (union_subset i j))).elim
  · exact ⟨a,b,ai,bi,c,eq cut c i j,eq cut.swap c' j i⟩
  · exact ⟨b,a,bi,ai,c',eq cut c' j i,eq cut.swap c i j⟩
  · exact (both cut (c.symm.subset.trans (union_subset i j))).elim

private theorem side_frontier {W : Set Y} (o : IsOpen W) (co : IsConnected W) (hq : q ∈ W) :
    side (frontier W) q = W := by
  have sub : W ⊆ (frontier W)ᶜ := fun _ w t => t.2 (o.interior_eq.symm ▸ w)
  have cov : side (frontier W) q ⊆ W ∪ (closure W)ᶜ := by
    intro w hw
    by_cases h : w ∈ closure W
    · exact Or.inl (by by_contra no; exact side_sub _ _ hw ⟨h,fun i => no (interior_subset i)⟩)
    · exact Or.inr h
  exact Set.Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_left_of_subset_union o
      isClosed_closure.isOpen_compl (disjoint_left.mpr (fun _ h m => m (subset_closure h)))
      cov ⟨q,mem_connectedComponentIn (sub hq),hq⟩)
    (co.isPreconnected.subset_connectedComponentIn hq sub)

private theorem next_cut {u v : Y} (d : Path u v) (di : Injective d)
    (h : SphereCut C q A U V) (hd : Nonempty (D ≃ₜ Circle)) (qd : q ∈ Dᶜ)
    (dv : D ⊆ side C q) (dq : side D q ⊆ V)
    (da : D ⊆ A ∪ range d) (ad : range d ⊆ D) (meet : A ∩ range d = {u,v}) :
    ∃ W, SphereCut (frontier V) q (range d) W (side D q) := by
  have qv := dq (mem_connectedComponentIn qd)
  have mid (t : I) (l : 0 < t.val) (r : t.val < 1) : d t ∈ V := by
    have dt := ad (mem_range_self t)
    have off : d t ∉ A := by
      intro m
      rcases meet.subset ⟨m,mem_range_self t⟩ with e|e
      · exact l.ne' (congrArg Subtype.val (di (e.trans d.source.symm)))
      · exact r.ne (congrArg Subtype.val (di (e.trans d.target.symm)))
    have cl := closure_mono dq ((frontier_jordan_side hd qd).symm.subset dt).1
    exact (h.cover.symm.subset ⟨dv dt,off⟩).resolve_left
      (fun m => disjoint_left.mp (h.disjoint.closure_right h.open_left) m cl)
  have s := side_frontier h.open_right h.connected_right qv
  obtain ⟨W,X,k⟩ := sphere_crosscut h.circle_right
    (show q ∈ (frontier V)ᶜ from fun m => m.2 (h.open_right.interior_eq.symm ▸ qv))
    d.continuous di (by rw [d.source]; exact (h.seam.symm.subset (meet.symm.subset (Or.inl rfl)).1).2)
    (by rw [d.target]; exact (h.seam.symm.subset (meet.symm.subset (Or.inr rfl)).1).2)
    (fun t l r => s.symm ▸ mid t l r)
  have cov : W ∪ X = V \ range d := k.cover.trans (by rw [s])
  have sub : V \ range d ⊆ Dᶜ := fun z hz m =>
    (da m).elim (h.cover.subset (Or.inr hz.1)).2 hz.2
  have inside : side D q ⊆ V \ range d :=
    fun _ m => ⟨dq m,fun n => side_sub _ _ m (ad n)⟩
  have eq : connectedComponentIn (V \ range d) q = side D q :=
    Set.Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (inside (mem_connectedComponentIn qd)))
        ((connectedComponentIn_subset _ _).trans sub))
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn qd) inside)
  rw [← s] at eq
  rcases cov.symm.subset (inside (mem_connectedComponentIn qd)) with i|i
  · rw [k.components.1 q i] at eq
    exact ⟨X,eq ▸ k.swap⟩
  · rw [k.components.2 q i] at eq
    exact ⟨W,eq ▸ k⟩

/-- Cut along prescribed seams and a prescribed pair of complementary
arcs on the second boundary. The first boundary arcs are recovered by separation. -/
theorem OuterSides.cells_of_prescribed_seams (h : OuterSides P C D p q) (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (ec : Disjoint C P) (ed : Disjoint D P) (apart : Disjoint C D)
    {x y u v : Y} (l : Path x u) (r : Path y v) (c d : Path u v)
    (li : Injective l) (ri : Injective r) (lr : Disjoint (range l) (range r))
    (lc : range l ∩ C = {x}) (rc : range r ∩ C = {y})
    (ld : range l ∩ D = {u}) (rd : range r ∩ D = {v})
    (rs : range l ∪ range r ⊆ C ∪ side C q)
    (ro : Disjoint (range l ∪ range r) (side D q))
    (ci : Injective c) (di : Injective d) (cd : range c ∪ range d = D)
    (ij : range c ∩ range d = {u,v}) :
    ∃ (a b : Path x y) (U V : Set Y), Injective a ∧ Injective b ∧
      range a ∪ range b = C ∧
      IsOpen U ∧ IsConnected U ∧ Nonempty (↥(frontier U) ≃ₜ Circle) ∧
      IsOpen V ∧ IsConnected V ∧ Nonempty (↥(frontier V) ≃ₜ Circle) ∧
      frontier U = (range l ∪ range r) ∪ (range a ∪ range c) ∧
      frontier V = (range l ∪ range r) ∪ (range b ∪ range d) ∧
      closure U ∩ closure V = range l ∪ range r ∧
      closure U ∪ closure V = betweenRegion C D p q := by
  have qc := disjoint_right.mp ec h.right
  have qd := disjoint_right.mp ed h.right
  have pc := disjoint_right.mp ec h.left
  have ⟨outer,inner⟩ := outside_of_circle hd apart.symm qd h.right_clear
  have xy : x ≠ y := fun e => disjoint_left.mp lr ⟨0,l.source⟩ ⟨0,r.source.trans e.symm⟩
  have cs : range c ⊆ D := subset_union_left.trans cd.subset
  have ds : range d ⊆ D := subset_union_right.trans cd.subset
  let α := (l.trans c).trans r.symm
  have ca : Continuous α := α.continuous
  have ia : Injective α := by
    apply chain_inj
    · exact chain_inj li ci (fun _ a b => ld.subset ⟨a,cs b⟩)
    · exact ri.comp (show Injective unitInterval.symm from
        (show Involutive unitInterval.symm from unitInterval.symm_symm).injective)
    · rw [Path.trans_range, Path.symm_range]
      rintro z (m|m) n
      · exact (disjoint_left.mp lr m n).elim
      exact rd.subset ⟨n,cs m⟩
  let R := range l ∪ range r
  have ar : range α = R ∪ range c := by
    unfold α R
    rw [Path.trans_range,Path.trans_range,Path.symm_range,union_right_comm]
  have ac : range α ∩ C = {x,y} := by
    rw [ar,union_inter_distrib_right,(apart.symm.mono_left cs).inter_eq,union_empty]
    unfold R
    rw [union_inter_distrib_right,lc,rc,singleton_union]
  have hit : R ∩ D = {u,v} := by unfold R;rw [union_inter_distrib_right,ld,rd,singleton_union]
  have ad : range α ∩ range d = {u,v} := by
    rw [ar,union_inter_distrib_right,ij]
    exact union_eq_self_of_subset_left ((inter_subset_inter_right R ds).trans hit.subset)
  have asub : range α ⊆ C ∪ side C q :=
    ar.subset.trans (union_subset rs (cs.trans (inner.trans subset_union_right)))
  have inside (t : I) (a : 0 < t.val) (b : t.val < 1) : α t ∈ side C q := by
    refine (asub (mem_range_self _)).resolve_left ?_
    intro m
    rcases ac.subset ⟨mem_range_self t,m⟩ with e|e
    · exact a.ne' (congrArg Subtype.val (ia (e.trans α.source.symm)))
    · exact b.ne (congrArg Subtype.val (ia (e.trans α.target.symm)))
  obtain ⟨U,V,k⟩ := sphere_crosscut hc qc ca ia (by rw [α.source];exact (lc.symm.subset rfl).2)
    (by rw [α.target]; exact (rc.symm.subset rfl).2) inside
  have ov : side D q ⊆ U ∪ V := by
    rw [k.cover]
    intro z hz
    exact ⟨outer hz,fun m => (ar.subset m).elim (fun n => disjoint_left.mp ro n hz)
      (fun n => side_sub _ _ hz (cs n))⟩
  obtain ⟨U,V,k,vq⟩ : ∃ U V, SphereCut C q (range α) U V ∧ side D q ⊆ V := by
    rcases isPreconnected_connectedComponentIn.subset_or_subset k.open_left k.open_right
      k.disjoint ov with m|m
    · exact ⟨V,U,k.swap,m⟩
    exact ⟨U,V,k,m⟩
  obtain ⟨a,b,ai,bi,ab,au,bv⟩ := k.choose_edges hc ca ia ac xy
  have dt : D ⊆ range α ∪ range d :=
    cd.symm.subset.trans (union_subset_union (subset_union_right.trans ar.symm.subset) Set.Subset.rfl)
  obtain ⟨W,e⟩ := next_cut d di k hd qd inner vq dt ds ad
  have edg := e.edges
  have sm := e.seam
  rw [frontier_jordan_side hd qd] at edg sm
  have sq : side (frontier V) q = V :=
    side_frontier k.open_right k.connected_right (vq (mem_connectedComponentIn qd))
  have cov := e.cover
  rw [sq] at cov
  have ud : frontier W = R ∪ (range b ∪ range d) := by
    ext t
    constructor
    · intro m
      rcases edg.subset (Or.inl m) with i|i
      · rcases bv.subset i with n|n
        · rcases ar.subset n with j|j
          · exact Or.inl j
          exact Or.inr (Or.inr (sm.subset ⟨m,cs j⟩))
        exact Or.inr (Or.inl n)
      exact Or.inr (Or.inr i)
    · rintro (m|m|m)
      · by_cases td : t ∈ D
        · exact (sm.symm.subset (ij.symm.subset (hit.subset ⟨m,td⟩)).2).1
        exact (edg.symm.subset (Or.inl (bv.symm.subset (Or.inl (ar.symm.subset (Or.inl m)))))).resolve_right td
      · exact (edg.symm.subset (Or.inl (bv.symm.subset (Or.inr m)))).resolve_right
          (disjoint_left.mp apart (ab.subset (Or.inr m)))
      exact (sm.symm.subset m).1
  have vw : W ⊆ V := fun _ m => (cov.subset (Or.inl m)).1
  have dis := k.disjoint.mono_right vw
  have sep : Disjoint (side C p) (side C q) := by
    refine disjoint_left.mpr fun t a b => ?_
    exact disjoint_left.mp h.apart (by rw [same a b]; exact mem_connectedComponentIn qc)
      (mem_connectedComponentIn qd)
  refine ⟨a,b,U,W,ai,bi,ab,
    k.open_left,k.connected_left,k.circle_left,e.open_left,e.connected_left,e.circle_left,?_,ud,?_,?_⟩
  · rw [au,ar,union_assoc,union_comm (range c)]
  · ext t
    constructor
    · rintro ⟨tu,tw⟩
      have fu : t ∈ frontier U := ⟨tu,fun m =>
        disjoint_left.mp (dis.closure_right k.open_left) (interior_subset m) tw⟩
      have fw : t ∈ frontier W := ⟨tw,fun m =>
        disjoint_left.mp (dis.closure_left e.open_left) tu (interior_subset m)⟩
      have fv : t ∈ frontier V := ⟨closure_mono vw tw,fun m =>
        disjoint_left.mp (k.disjoint.closure_left k.open_right) tu (interior_subset m)⟩
      rcases ar.subset (k.seam.subset ⟨fu,fv⟩) with m|m
      · exact m
      exact (hit.symm.subset (ij.subset ⟨m,sm.subset ⟨fw,cs m⟩⟩)).1
    · intro m
      exact ⟨(au.symm.subset (Or.inl (ar.symm.subset (Or.inl m)))).1,
        (ud.symm.subset (Or.inl m)).1⟩
  · have cl := (h.region hc hd).1
    refine Set.Subset.antisymm (union_subset (closure_minimal ?_ cl) (closure_minimal ?_ cl)) ?_
    · intro t m n
      exact n.elim (disjoint_right.mp sep (k.cover.subset (Or.inl m)).1)
        (fun o => disjoint_left.mp k.disjoint m (vq o))
    · intro t m n
      exact n.elim (disjoint_right.mp sep (k.cover.subset (Or.inr (vw m))).1)
        (disjoint_left.mp e.disjoint m)
    intro t m
    have edge : frontier U ∪ frontier W ⊆ closure U ∪ closure W :=
      union_subset_union frontier_subset_closure frontier_subset_closure
    by_cases tc : t ∈ C
    · rcases ab.symm.subset tc with i|i
      · exact edge (Or.inl (au.symm.subset (Or.inr i)))
      exact edge (Or.inr (ud.symm.subset (Or.inr (Or.inl i))))
    have ts := two_of_circle hc pc qc (show t ∈ Cᶜ from tc)
      (disjoint_right.mp sep (mem_connectedComponentIn qc)) (fun n => m (Or.inl n))
    by_cases ta : t ∈ range α
    · exact edge (Or.inl (k.seam.symm.subset ta).1)
    rcases k.cover.symm.subset ⟨ts,ta⟩ with i|i
    · exact Or.inl (subset_closure i)
    by_cases j : t ∈ range d
    · exact edge (Or.inr (sm.symm.subset j).1)
    exact Or.inr (subset_closure ((cov.symm.subset ⟨i,j⟩).resolve_right (fun n => m (Or.inr n))))

/-- Two disjoint arcs between the boundary circles divide the entire
closed region into two Jordan disks. Each boundary is presented as the
union of the two seams and the indicated arcs of the two circles. -/
theorem OuterSides.cells_of_circles (h : OuterSides P C D p q) (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (ec : Disjoint C P) (ed : Disjoint D P) (apart : Disjoint C D) :
    ∃ (x y u v : Y) (l : Path x u) (r : Path y v) (a b : Path x y) (c d : Path u v)
      (U V : Set Y), Injective l ∧ Injective r ∧ Injective a ∧ Injective b ∧
      Injective c ∧ Injective d ∧ Disjoint (range l) (range r) ∧
      range l ∩ C = {x} ∧ range r ∩ C = {y} ∧ range l ∩ D = {u} ∧ range r ∩ D = {v} ∧
      range a ∪ range b = C ∧ range c ∪ range d = D ∧
      IsOpen U ∧ IsConnected U ∧ Nonempty (↥(frontier U) ≃ₜ Circle) ∧
      IsOpen V ∧ IsConnected V ∧ Nonempty (↥(frontier V) ≃ₜ Circle) ∧
      frontier U = (range l ∪ range r) ∪ (range a ∪ range c) ∧
      frontier V = (range l ∪ range r) ∪ (range b ∪ range d) ∧
      closure U ∩ closure V = range l ∪ range r ∧
      closure U ∪ closure V = betweenRegion C D p q := by
  obtain ⟨x,y,u,v,l,r,li,ri,lr,lc,rc,ld,rd,rs,ro⟩ := h.rays_of_circles hc hd ec ed apart
  have uv : u ≠ v := fun e => disjoint_left.mp lr ⟨1,l.target⟩ ⟨1,r.target.trans e.symm⟩
  obtain ⟨c,d,ci,di,cd,ij⟩ := jordan_paths hd (ld.symm.subset rfl).2 (rd.symm.subset rfl).2 uv
  obtain ⟨a,b,U,V,ai,bi,ab,m⟩ := h.cells_of_prescribed_seams hc hd ec ed apart
    l r c d li ri lr lc rc ld rd rs ro ci di cd ij
  exact ⟨x,y,u,v,l,r,a,b,c,d,U,V,li,ri,ai,bi,ci,di,lr,lc,rc,ld,rd,ab,cd,m⟩

theorem OuterSides.cells (h : OuterSides P C D p q) (ec : EssentialCurve P C)
    (ed : EssentialCurve P D) (apart : Disjoint C D) :
    ∃ (x y u v : Y) (l : Path x u) (r : Path y v) (a b : Path x y) (c d : Path u v)
      (U V : Set Y), Injective l ∧ Injective r ∧ Injective a ∧ Injective b ∧
      Injective c ∧ Injective d ∧ Disjoint (range l) (range r) ∧
      range l ∩ C = {x} ∧ range r ∩ C = {y} ∧ range l ∩ D = {u} ∧ range r ∩ D = {v} ∧
      range a ∪ range b = C ∧ range c ∪ range d = D ∧
      IsOpen U ∧ IsConnected U ∧ Nonempty (↥(frontier U) ≃ₜ Circle) ∧
      IsOpen V ∧ IsConnected V ∧ Nonempty (↥(frontier V) ≃ₜ Circle) ∧
      frontier U = (range l ∪ range r) ∪ (range a ∪ range c) ∧
      frontier V = (range l ∪ range r) ∪ (range b ∪ range d) ∧
      closure U ∩ closure V = range l ∪ range r ∧
      closure U ∪ closure V = betweenRegion C D p q :=
  h.cells_of_circles ec.1 ed.1 ec.2.1 ed.2.1 apart


/-- A finite sequence of cuts. Each new crosscut is required to be proper
in the current face, with no assumptions about the two resulting faces. -/
inductive RefineFaces : Set (Set Y) → Set (Set Y) → Prop
  | stop (F) : RefineFaces F F
  | step {F G : Set (Set Y)} {W L R : Set Y} {z : Y} {a : I → Y}
      (hw : W ∈ F) (hz : z ∈ W) (cut : SphereCut (frontier W) z (range a) L R)
      (next : RefineFaces (insert L (insert R (F \ {W}))) G) : RefineFaces F G

def JordanFaces (F : Set (Set Y)) : Prop :=
  F.Finite ∧ (∀ W ∈ F, IsOpen W ∧ IsConnected W ∧ Nonempty (↥(frontier W) ≃ₜ Circle)) ∧
    F.PairwiseDisjoint id

theorem JordanFaces.cut {F : Set (Set Y)} (hf : JordanFaces F) {W L R : Set Y}
    (hw : W ∈ F) (hz : z ∈ W) {a : I → Y}
    (k : SphereCut (frontier W) z (range a) L R) :
    JordanFaces (insert L (insert R (F \ {W}))) ∧
    closure L ∪ closure R = closure W := by
  obtain ⟨wo,wc,_⟩ := hf.2.1 W hw
  have cv := k.cover
  rw [side_frontier wo wc hz] at cv
  have sub : L ∪ R ⊆ W := cv.subset.trans sdiff_subset
  have left : L ⊆ W := subset_union_left.trans sub
  have right : R ⊆ W := subset_union_right.trans sub
  constructor
  · refine ⟨((hf.1.sdiff (t := {W})).insert R).insert L,?_,?_⟩
    · rintro T (rfl|rfl|ht)
      · exact ⟨k.open_left,k.connected_left,k.circle_left⟩
      · exact ⟨k.open_right,k.connected_right,k.circle_right⟩
      exact hf.2.1 T ht.1
    · have d (T) (m : T ∈ F \ {W}) : Disjoint W T :=
        hf.2.2 hw m.1 (fun e => m.2 e.symm)
      rintro A (rfl|rfl|ha) B (rfl|rfl|hb) ne
      · exact (ne rfl).elim
      · exact k.disjoint
      · exact (d _ hb).mono_left left
      · exact k.disjoint.symm
      · exact (ne rfl).elim
      · exact (d _ hb).mono_left right
      · exact ((d _ ha).mono_left left).symm
      · exact ((d _ ha).mono_left right).symm
      · exact hf.2.2 ha.1 hb.1 ne
  · refine Subset.antisymm (union_subset (closure_mono left) (closure_mono right))
      (closure_minimal ?_ (isClosed_closure.union isClosed_closure))
    intro x hx
    by_cases m : x ∈ range a
    · exact Or.inl (k.seam.symm.subset m).1.1
    exact union_subset_union subset_closure subset_closure (cv.symm.subset ⟨hx,m⟩)

theorem RefineFaces.preserves {F G : Set (Set Y)} (h : RefineFaces F G)
    (hf : JordanFaces F) :
    JordanFaces G ∧ (⋃ W ∈ G, closure W) = ⋃ W ∈ F, closure W := by
  induction h with
  | stop => exact ⟨hf,rfl⟩
  | @step F G W L R z a hw hz k next ih =>
    obtain ⟨valid,eq⟩ := hf.cut hw hz k
    obtain ⟨hg,cov⟩ := ih valid
    refine ⟨hg,cov.trans ?_⟩
    rw [biUnion_insert,biUnion_insert,← union_assoc,eq,← biUnion_insert]
    rw [insert_sdiff_singleton,insert_eq_of_mem hw]

/-- A disk cannot leave a prescribed box if its boundary lies inside
and the connected exterior meets the other side. -/
theorem sector_inside_box {W K : Set Y} (wo : IsOpen W)
    (bd : frontier W ⊆ K) (conn : IsPreconnected Kᶜ)
    (out : ∃ x, x ∉ K ∧ x ∉ closure W) : closure W ⊆ K := by
  have cv : Kᶜ ⊆ (closure W)ᶜ ∪ W := by
    intro x hx
    by_cases h : x ∈ closure W
    · exact Or.inr (by by_contra n; exact hx (bd ⟨h,fun m => n (interior_subset m)⟩))
    exact Or.inl h
  have sub := conn.subset_left_of_subset_union isClosed_closure.isOpen_compl wo
    (disjoint_left.mpr fun _ a b => a (subset_closure b)) cv out
  exact fun x hx => by by_contra n; exact sub n hx

theorem JordanFaces.insert_ray {F : Set (Set Y)} (hf : JordanFaces F)
    (a : I → Y) (ca : Continuous a) (ia : Injective a)
    (a0 : a 0 ∉ ⋃₀ F) (a1 : a 1 ∉ ⋃₀ F)
    (mid : MapsTo a (Ioo 0 1) (⋃₀ F)) :
    ∃ G, JordanFaces G ∧ (⋃ W ∈ G, closure W) = (⋃ W ∈ F, closure W) ∧
      ⋃₀ G = (⋃₀ F) \ range a := by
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
      rw [side_frontier wo wc atw]
      exact inside (mem_image_of_mem a (show s ∈ Ioo (0:I) 1 from ⟨l,r⟩)))
  have step := RefineFaces.step hw atw k (.stop _)
  obtain ⟨hg,cov⟩ := step.preserves hf
  refine ⟨_,hg,cov,?_⟩
  have cv := k.cover
  rw [side_frontier wo wc atw] at cv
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

theorem JordanFaces.finite_rays {F : Set (Set Y)} (hf : JordanFaces F)
    {ι : Type} (a : ι → I → Y) (ca : ∀ i, Continuous (a i)) (ia : ∀ i, Injective (a i))
    (sep : ∀ i j, i ≠ j → Disjoint (range (a i)) (range (a j)))
    (a0 : ∀ i, a i 0 ∉ ⋃₀ F) (a1 : ∀ i, a i 1 ∉ ⋃₀ F)
    (mid : ∀ i, MapsTo (a i) (Ioo 0 1) (⋃₀ F)) (s : Finset ι) :
    ∃ G, JordanFaces G ∧ (⋃ W ∈ G, closure W) = (⋃ W ∈ F, closure W) ∧
      ⋃₀ G = (⋃₀ F) \ ⋃ i ∈ s, range (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨F,hf,rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨G,hg,cov,un⟩ := ih
    have m : MapsTo (a i) (Ioo 0 1) (⋃₀ G) := by
      rw [un]
      intro t ht
      refine ⟨mid i ht,?_⟩
      intro bad
      obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp bad
      exact disjoint_left.mp (sep i j (fun e => hi (e.symm ▸ hj))) (mem_range_self t) h
    obtain ⟨H,hh,ch,uh⟩ := hg.insert_ray (a i) (ca i) (ia i)
      (by rw [un]; exact fun h => a0 i h.1) (by rw [un]; exact fun h => a1 i h.1) m
    refine ⟨H,hh,ch.trans cov,?_⟩
    rw [uh,un,Finset.set_biUnion_insert,sdiff_sdiff_left,union_comm]

theorem OuterSides.finite_jordan_partition (h : OuterSides P C D p q) (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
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
      ⋃₀ G = betweenRegion C D p q \ (C ∪ D ∪ (range l ∪ range r) ∪ ⋃ i, range (a i)) := by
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
  obtain ⟨G,hg,cg,ug⟩ := hf.finite_rays a ca ia sep
    (fun i => by rw [un]; exact fun m => m.2 (Or.inl (Or.inl (a0 i))))
    (fun i => by rw [un]; exact fun m => m.2 (Or.inl (Or.inr (a1 i))))
    (fun i => by rw [un]; exact mid i) Finset.univ
  refine ⟨G,hg,?_,?_⟩
  · simpa using cg.trans (by simpa using cov : (⋃ W ∈ ({U,V} : Set (Set Y)), closure W) = _)
  · rw [ug,un,sdiff_sdiff_left]
    simp

theorem JordanFaces.regular {F : Set (Set Y)} (hf : JordanFaces F) {W : Set Y}
    (hw : W ∈ F) : interior (closure W) = W := by
  obtain ⟨wo,wc,wj⟩ := hf.2.1 W hw
  obtain ⟨p,hp⟩ := wc.nonempty
  have eq := side_frontier wo wc hp
  have other : ∃ q ∈ (frontier W)ᶜ, q ∉ side (frontier W) p := by
    obtain ⟨a,ha,b,hb,sep⟩ := separation_of_sphere (Homeomorph.refl Y) ∅ (frontier W) wj
      (disjoint_empty _)
    by_contra! no
    apply sep
    rw [← connectedComponentIn_eq (no a ha)]
    exact no b hb
  obtain ⟨q,hq,away⟩ := other
  have dis : Disjoint W (side (frontier W) q) := by
    refine disjoint_left.mpr fun x a b => ?_
    have m := eq.symm.subset a
    exact away (by rw [same m b]; exact mem_connectedComponentIn hq)
  have cl := dis.closure_left (open_side_of_circle wj q)
  refine Subset.antisymm ?_ (interior_maximal subset_closure wo)
  intro x hx
  by_contra miss
  have m : x ∈ frontier W := ⟨interior_subset hx,fun n => miss (interior_subset n)⟩
  have bd := (frontier_jordan_side wj hq).symm.subset m
  exact disjoint_left.mp ((cl.mono_left interior_subset).symm.closure_left isOpen_interior) bd.1 hx

theorem JordanFaces.overlap {F : Set (Set Y)} (hf : JordanFaces F) {W T : Set Y}
    (hw : W ∈ F) (ht : T ∈ F) (ne : W ≠ T) :
    closure W ∩ closure T ⊆ frontier (closure W) := by
  intro x hx
  refine ⟨subset_closure hx.1,?_⟩
  rw [hf.regular hw]
  have d : Disjoint T W := hf.2.2 ht hw (Ne.symm ne)
  exact fun m => disjoint_left.mp (d.closure_left (hf.2.1 W hw).1) hx.2 m

end Surface.Annulus
end
