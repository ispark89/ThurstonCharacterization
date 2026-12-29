/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.SideIntersection
public import Schoenflies.GeneralCrosscut
public import Schoenflies.ModelCurve

@[expose] public section
open Surface.Curves
/-! # Crosscuts in a sphere Jordan domain

The input arc is only a continuous injection. The two boundary curves
are obtained by the planar two-arc decomposition in a disk chart.
Exhaustion of the domain follows from the connected-intersection lemma,
so no polygonality assumption on the crosscut is needed.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Separation
open Pants
variable {D C E : Set Y} {p q : Y} {α : I → Y}

private theorem plane_arc {F : I → Schoenflies.Plane}
    (cf : Continuous F) (fi : Injective F) :
    Schoenflies.IsArcBetween (range F) (F 0) (F 1) := by
  let f := Set.IccExtend (show (0:ℝ) ≤ 1 from zero_le_one) F
  have val (t : I) : f t.val = F t := Set.IccExtend_of_mem _ _ t.property
  refine ⟨f,?_,?_,?_,val 0,val 1⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (show Set.domRestrict I f = F from funext val).symm ▸ cf
  · intro x hx y hy h
    exact congrArg Subtype.val (fi (((val ⟨x,hx⟩).symm.trans h).trans (val ⟨y,hy⟩)))
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,(val _).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,val _⟩

/-- Cutting the boundary at the ends of a topological crosscut produces
two Jordan curves. Their intersection is exactly the arc. -/
theorem sphere_cut_curves (hd : Nonempty (D ≃ₜ Circle)) (hp : p ∈ Dᶜ)
    (ca : Continuous α) (ia : Injective α) (a0 : α 0 ∈ D) (a1 : α 1 ∈ D)
    (inside : ∀ t : I, 0 < t.val → t.val < 1 → α t ∈ side D p) :
    ∃ C E : Set Y, Nonempty (C ≃ₜ Circle) ∧ Nonempty (E ≃ₜ Circle) ∧
      C ∩ E = range α ∧ C ∪ E = D ∪ range α ∧ C ≠ E := by
  obtain ⟨j,cj,oj,ij,ball,sph⟩ := side_disk_chart hd hp
  let u : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let k := j ∘ u.symm
  have emb : IsEmbedding k := (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (cj.comp u.symm.continuous) (ij.comp u.symm.injective) (oj.comp u.symm.isOpenMap)).isEmbedding
  have kr : range k = range j := by
    unfold k
    rw [Set.range_comp,u.symm.surjective.range_eq,image_univ]
  have db : D ⊆ range k := by rw [kr,← sph]; exact image_subset_range _ _
  have inb : side D p ⊆ range k := by rw [kr,← ball]; exact image_subset_range _ _
  let B := k ⁻¹' D
  have kb : k '' B = D := image_preimage_eq_of_subset db
  let bc : B ≃ₜ Circle :=
    ((emb.homeomorphImage B).trans (Homeomorph.setCongr kb)).trans hd.some
  have jb := plane_jordan (C := B) ⟨bc⟩
  let F := invFun k ∘ α
  have lift (t : I) : k (F t) = α t := by
    apply invFun_eq
    rcases t.property.1.eq_or_lt with h|h
    · rw [show t = 0 from Subtype.ext h.symm]
      exact db a0
    rcases t.property.2.eq_or_lt with h'|h'
    · rw [show t = 1 from Subtype.ext h']
      exact db a1
    exact inb (inside t h h')
  have kf : k ∘ F = α := funext lift
  have cf : Continuous F := emb.continuous_iff.mpr (kf.symm ▸ ca)
  have fi : Injective F := by
    intro t s eq
    exact ia (((lift t).symm.trans (congrArg k eq)).trans (lift s))
  have ends (z : Schoenflies.Plane) (hz : z ∈ B) (m : z ∈ range F) :
      z = F 0 ∨ z = F 1 := by
    obtain ⟨t,rfl⟩ := m
    rcases t.property.1.eq_or_lt with h|h
    · exact Or.inl (congrArg F (Subtype.ext h.symm))
    rcases t.property.2.eq_or_lt with h'|h'
    · exact Or.inr (congrArg F (Subtype.ext h'))
    exact (side_sub _ _ (inside t h h') ((lift t) ▸ (show k (F t) ∈ D from hz))).elim
  have f0 : F 0 ∈ B := show k (F 0) ∈ D by rw [lift];exact a0
  have f1 : F 1 ∈ B := show k (F 1) ∈ D by rw [lift];exact a1
  obtain ⟨L,R,cut⟩ := Schoenflies.exists_isCutPair jb f0 f1 (fi.ne zero_ne_one)
  have circle {A : Set Schoenflies.Plane} (arc : Schoenflies.IsArcBetween A (F 0) (F 1))
      (sub : A ⊆ B) : Nonempty (↥(k '' (A ∪ range F)) ≃ₜ Circle) := by
    have jordan := Schoenflies.isJordanCurve_union arc (plane_arc cf fi)
      (fun z hz => ends z (sub hz))
    exact ⟨((emb.homeomorphImage _).symm.trans (jordan.homeomorph jb).some).trans bc⟩
  have img : k '' range F = range α := by rw [← range_comp,kf]
  refine ⟨_,_,circle cut.fst cut.fst_subset,circle cut.snd cut.snd_subset,?_,?_,?_⟩
  · rw [← image_inter emb.injective,← inter_union_distrib_right,cut.inter_eq,
      union_eq_self_of_subset_left (show {F 0,F 1} ⊆ range F from by
        rintro _ (rfl|rfl) <;> exact mem_range_self _),img]
  · rw [← image_union,show L ∪ range F ∪ (R ∪ range F) = (L ∪ R) ∪ range F by
      ext x; simp only [mem_union];tauto,cut.union_eq,image_union,kb,img]

  · intro eq
    have lr := emb.injective.image_injective eq
    apply cut.ne
    ext z
    have f (hz : z ∈ B) (m : z ∈ range F) : z ∈ L ∧ z ∈ R := by
      rcases ends z hz m with rfl|rfl
      · exact ⟨cut.fst.left_mem,cut.snd.left_mem⟩
      · exact ⟨cut.fst.right_mem,cut.snd.right_mem⟩
    constructor
    · intro hz
      rcases lr.subset (Or.inl hz) with h|h
      · exact h
      · exact (f (cut.fst_subset hz) h).2
    · intro hz
      rcases lr.symm.subset (Or.inl hz) with h|h
      · exact h
      · exact (f (cut.snd_subset hz) h).1

theorem frontier_jordan_side (hc : Nonempty (C ≃ₜ Circle)) (hp : p ∈ Cᶜ) :
    frontier (side C p) = C := by
  rw [(open_side_of_circle hc p).frontier_eq]
  ext z
  constructor
  · intro h
    by_contra miss
    obtain ⟨w,hw,hp'⟩ := mem_closure_iff.mp h.1 _ (open_side_of_circle hc z)
      (mem_connectedComponentIn miss)
    apply h.2
    rw [← same hw hp']
    exact mem_connectedComponentIn miss
  · intro h
    have m := (side_local_connected hc hp isOpen_univ (x := z) ⟨h,trivial⟩).1
    rw [inter_univ] at m
    exact ⟨m,fun e => side_sub _ _ e h⟩

private theorem other_component (hd : Nonempty (D ≃ₜ Circle)) (p : Y) :
    ∃ q ∈ Dᶜ, q ∉ side D p := by
  obtain ⟨a,ha,b,hb,sep⟩ := separation_of_sphere (Homeomorph.refl Y) ∅ D hd
    (disjoint_empty _)
  by_contra! no
  apply sep
  rw [← connectedComponentIn_eq (no a ha)]
  exact no b hb

private theorem cut_domain {T : Set Y}
    (hd : Nonempty (D ≃ₜ Circle)) (hp : p ∈ Dᶜ) (hq : q ∈ Dᶜ)
    (sep : q ∉ side D p) (hc : Nonempty (C ≃ₜ Circle))
    (ct : T ⊆ C) (cd : C ⊆ D ∪ side D p) :
    q ∈ Cᶜ ∧ ∃ x ∈ Cᶜ, x ∉ side C q ∧ side C x ⊆ side D p \ T := by
  have qc : q ∈ Cᶜ := fun h => (cd h).elim hq sep
  have out : side D q ⊆ Cᶜ := by
    intro z hz h
    rcases cd h with m|m
    · exact side_sub _ _ hz m
    · exact sep (by rw [← same hz m]; exact mem_connectedComponentIn hq)
  have extn : side D q ⊆ side C q :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hq) out
  obtain ⟨x,hx,xq⟩ := other_component hc q
  have dis : Disjoint (side C x) (side D q) := by
    apply disjoint_left.mpr
    intro z hz m
    exact xq (by rw [← same hz (extn m)];exact mem_connectedComponentIn hx)
  refine ⟨qc,x,hx,xq,?_⟩
  intro z hz
  have zd : z ∈ Dᶜ := by
    intro h
    rw [← frontier_jordan_side hd hq] at h
    obtain ⟨w,hw,h'⟩ := mem_closure_iff.mp h.1 _ (open_side_of_circle hc x) hz
    exact disjoint_left.mp dis hw h'
  have pq : p ∉ side D q := by
    intro h
    exact sep (by rw [← show side D q = side D p from connectedComponentIn_eq h]
                  exact mem_connectedComponentIn hq)
  exact ⟨two_of_circle hd hq hp zd pq (disjoint_left.mp dis hz),fun m => side_sub _ _ hz (ct m)⟩

/-- The two Jordan regions of a crosscut in an open disk on the sphere.
The equalities of frontiers specify both shared and unshared pieces. -/
structure SphereCut (D : Set Y) (p : Y) (T U V : Set Y) : Prop where
  open_left : IsOpen U
  open_right : IsOpen V
  connected_left : IsConnected U
  connected_right : IsConnected V
  disjoint : Disjoint U V
  cover : U ∪ V = side D p \ T
  circle_left : Nonempty (↥(frontier U) ≃ₜ Circle)
  circle_right : Nonempty (↥(frontier V) ≃ₜ Circle)
  seam : frontier U ∩ frontier V = T
  edges : frontier U ∪ frontier V = D ∪ T

/-- Topological sphere version of the crosscut theorem. The endpoints
and the whole interior are controlled; there is no differentiability or
piecewise-linearity restriction on the embedded arc. -/
theorem sphere_crosscut (hd : Nonempty (D ≃ₜ Circle)) (hp : p ∈ Dᶜ)
    (ca : Continuous α) (ia : Injective α) (a0 : α 0 ∈ D) (a1 : α 1 ∈ D)
    (inside : ∀ t : I, 0 < t.val → t.val < 1 → α t ∈ side D p) :
    ∃ U V, SphereCut D p (range α) U V := by
  obtain ⟨C,E,hc,he,meet,un,ne⟩ := sphere_cut_curves hd hp ca ia a0 a1 inside
  obtain ⟨q,hq,sep⟩ := other_component hd p
  have tsub : range α ⊆ D ∪ side D p := by
    rintro _ ⟨t,rfl⟩
    rcases t.property.1.eq_or_lt with a|a
    · rw [show t = 0 from Subtype.ext a.symm]
      exact Or.inl a0
    rcases t.property.2.eq_or_lt with b|b
    · rw [show t = 1 from Subtype.ext b]
      exact Or.inl a1
    exact Or.inr (inside t a b)
  have sub : C ∪ E ⊆ D ∪ side D p := by rw [un]; exact union_subset subset_union_left tsub
  have tc : range α ⊆ C := by rw [← meet];exact inter_subset_left
  have te : range α ⊆ E := by rw [← meet];exact inter_subset_right
  obtain ⟨qc,x,hx,xq,xsub⟩ :=
    cut_domain hd hp hq sep hc tc (subset_union_left.trans sub)
  obtain ⟨_,y,hy,_,ysub⟩ :=
    cut_domain hd hp hq sep he te (subset_union_right.trans sub)
  have fc := frontier_jordan_side hc hx
  have fe := frontier_jordan_side he hy
  have miss {z : Y} (hz : z ∈ side D p \ range α) : z ∉ C ∪ E := by
    rw [un]
    exact fun h => h.elim (side_sub _ _ hz.1) hz.2
  have dis : Disjoint (side C x) (side E y) := by
    apply disjoint_left.mpr
    intro z zx zy
    have cx : side C x ⊆ Eᶜ := fun _ h m => miss (xsub h) (Or.inr m)
    have ey : side E y ⊆ Cᶜ := fun _ h m => miss (ysub h) (Or.inl m)
    have eq : side C x = side E y := by
      refine Set.Subset.antisymm ?_ ?_
      · rw [show side E y = side E z from connectedComponentIn_eq zy]
        exact isPreconnected_connectedComponentIn.subset_connectedComponentIn zx cx
      · rw [show side C x = side C z from connectedComponentIn_eq zx]
        exact isPreconnected_connectedComponentIn.subset_connectedComponentIn zy ey
    exact ne (fc.symm.trans ((congrArg frontier eq).trans fe))
  refine ⟨side C x,side E y,open_side_of_circle hc _,open_side_of_circle he _,
    ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩,
    ⟨⟨y,mem_connectedComponentIn hy⟩,isPreconnected_connectedComponentIn⟩,dis,?_,
    by rw [fc];exact hc,by rw [fe];exact he,by rw [fc,fe];exact meet,by rw [fc,fe];exact un⟩
  have arc : C ∩ side D p = α '' Ioo (0:I) 1 := by
    ext z
    constructor
    · rintro ⟨zc,zd⟩
      have h : z ∈ D ∪ range α := un.subset (Or.inl zc)
      obtain ⟨s,rfl⟩ := h.resolve_left (side_sub _ _ zd)
      have a : s ≠ 0 := fun h => side_sub _ _ zd (h.symm ▸ a0)
      have b : s ≠ 1 := fun h => side_sub _ _ zd (h.symm ▸ a1)
      exact ⟨s,⟨lt_of_le_of_ne bot_le a.symm,lt_of_le_of_ne le_top b⟩,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨tc (mem_range_self _),inside s hs.1 hs.2⟩
  have pc := side_intersection_connected hc qc (open_side_of_circle hd p)
    isPreconnected_connectedComponentIn (by rw [arc];exact isPreconnected_Ioo.image α ca.continuousOn)
  have ex : side C q ∩ side D p ⊆ Eᶜ := by
    rintro z ⟨zq,zd⟩ ze
    have m := un.subset (Or.inr ze)
    exact side_sub _ _ zq (tc (m.resolve_left (side_sub _ _ zd)))
  have ymem : y ∈ side C q ∩ side D p := by
    have yy := mem_connectedComponentIn hy
    have ry := ysub yy
    have cy : y ∈ Cᶜ := fun m => miss ry (Or.inl m)
    have qx : q ∉ side C x := fun h =>
      xq (by rw [← show side C x = side C q from connectedComponentIn_eq h]
             exact mem_connectedComponentIn hx)
    exact ⟨two_of_circle hc hx qc cy qx (disjoint_right.mp dis yy),ry.1⟩
  refine Set.Subset.antisymm (union_subset xsub ysub) ?_
  intro z hz
  by_cases zx : z ∈ side C x
  · exact Or.inl zx
  have zc : z ∈ Cᶜ := fun m => miss hz (Or.inl m)
  have zq : z ∈ side C q := by
    by_contra no
    exact zx (two_of_circle hc qc hx zc xq no)
  exact Or.inr (pc.subset_connectedComponentIn ymem ex ⟨zq,hz.1⟩)


/-- The two open regions in a sphere cut are precisely the connected
components of the domain minus the crosscut. -/
theorem SphereCut.components {T U V : Set Y} (cut : SphereCut D p T U V) :
    (∀ z ∈ U, connectedComponentIn (side D p \ T) z = U) ∧
    (∀ z ∈ V, connectedComponentIn (side D p \ T) z = V) := by
  rw [← cut.cover]
  have one {A B : Set Y} (oa : IsOpen A) (ob : IsOpen B) (ca : IsConnected A)
      (ab : Disjoint A B) {z : Y} (hz : z ∈ A) : connectedComponentIn (A ∪ B) z = A :=
    Set.Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_left_of_subset_union oa ob ab
       (connectedComponentIn_subset _ _) ⟨z,mem_connectedComponentIn (Or.inl hz),hz⟩)
      (ca.isPreconnected.subset_connectedComponentIn hz subset_union_left)
  refine ⟨fun z hz => one cut.open_left cut.open_right cut.connected_left cut.disjoint hz,?_⟩
  rw [union_comm]
  exact fun z hz => one cut.open_right cut.open_left cut.connected_right cut.disjoint.symm hz

end Surface.Separation
end
