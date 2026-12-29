/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.JordanGlue
public import Foundations.SurfaceTopology.Disk.DiskNeighborhood
public import Foundations.SurfaceTopology.Disk.SurfaceInvariance
@[expose] public section
open Set Function Metric Topology Filter Surface Surface.Isotopy
open scoped unitInterval
noncomputable section
namespace Surface.Disk
variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- The outer collar may be chosen after prescribing a neighborhood
of the fixed inner disk's boundary. -/
theorem thin_outer_cell [ChartedSpace Plane S] (O B : IsotopyCell S)
    (bs : B.A ⊆ interior O.A) {W : Set S}
    (wo : IsOpen W) (bw : frontier B.A ⊆ W) :
    ∃ E : IsotopyCell S, B.A ⊆ interior E.A ∧
      E.A ⊆ interior O.A ∧ E.A \ interior B.A ⊆ W := by
  let U := interior O.A ∩ (interior B.A ∪ W)
  have uo : IsOpen U := isOpen_interior.inter (isOpen_interior.union wo)
  have bu : B.A ⊆ U := by
    intro x hx
    refine ⟨bs hx,?_⟩
    by_cases b : x ∈ interior B.A
    · exact Or.inl b
    · exact Or.inr (bw ⟨subset_closure hx,b⟩)
  obtain ⟨A,⟨e⟩,inc,sub⟩ := surface_disk_neighborhood
    (DiskRegion.mk B.e B.interior_iff) uo bu
  let d := DiskRegion.of_homeomorph e
  let E : IsotopyCell S := ⟨A,e,fun z => by
    rw [(isCompact_iff_compactSpace.mpr e.compactSpace).isClosed.frontier_eq]
    have norm := mem_closedBall_zero_iff.mp z.property
    exact ⟨fun h => le_antisymm norm (not_lt.mp (mt (d.interior_eq z).mpr h.2)),
      fun h => ⟨(e z).property,fun k => (lt_irrefl (1:ℝ)) (h ▸ (d.interior_eq z).mp k)⟩⟩⟩
  exact ⟨E,inc,fun _ hx => (sub hx).1,fun _ hx => (sub hx.1).2.resolve_left hx.2⟩

/-- A boundary-fixed map supported in a smaller cell extends to a
boundary-fixed map of the preassigned outer cell. -/
theorem extend_smaller_cell (O E : IsotopyCell S) (sub : E.A ⊆ interior O.A)
    (f : E.A ≃ₜ E.A) (fix : ∀ x : E.A, x.val ∈ frontier E.A → f x = x) :
    ∃ F : O.A ≃ₜ O.A,
      (∀ x : O.A, x.val ∈ frontier O.A → F x = x) ∧
      (∀ x : E.A, (F ⟨x.val,interior_subset (sub x.property)⟩).val = (f x).val) ∧
      ∀ x : O.A, x.val ∉ E.A → F x = x := by
  obtain ⟨u,ue,off⟩ := extend_closed_homeomorph E.closed f fix
  have forward (x : S) (hx : x ∈ O.A) : u x ∈ O.A := by
    by_cases h : x ∈ E.A
    · rw [ue ⟨x,h⟩]
      exact interior_subset (sub (f ⟨x,h⟩).property)
    · rwa [off x h]
  have im : u '' O.A = O.A := by
    refine Subset.antisymm (mapsTo_iff_image_subset.mp forward) ?_
    intro x hx
    by_cases hh : u.symm x ∈ O.A
    · exact ⟨u.symm x,hh,u.apply_symm_apply _⟩
    · have e := off (u.symm x) (fun k => hh (interior_subset (sub k)))
      exact (hh ((u.apply_symm_apply x).symm.trans e ▸ hx)).elim
  let F := (u.image O.A).trans (Homeomorph.setCongr im)
  have eq (x : O.A) : (F x).val = u x.val := rfl
  refine ⟨F,fun x hx => Subtype.ext (off x.val (fun h => hx.2 (sub h))),
    fun x => ue x,fun x hx => Subtype.ext (off x.val hx)⟩


/-- Shrink the inner side of the collar without changing any point
outside the prescribed boundary neighborhood. -/
theorem thin_inner_cell [ChartedSpace Plane S] (B : IsotopyCell S)
    {W : Set S} (wo : IsOpen W) (bw : frontier B.A ⊆ W) :
    ∃ L : IsotopyCell S, L.A ⊆ interior B.A ∧
      B.A \ interior L.A ⊆ W := by
  have bc : IsCompact B.A := isCompact_iff_compactSpace.mpr B.e.compactSpace
  obtain ⟨h,hb,off,hf,_⟩ := inward_moves_on_compact
    (bc.of_isClosed_subset isClosed_frontier (fun _ h => B.closed.closure_subset h.1))
    (Subset.rfl : frontier B.A ⊆ frontier B.A) (by
      intro x hx _
      let p := (chartAt Plane x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
      exact disk_local_inward (DiskRegion.mk B.e B.interior_iff) wo (bw hx) hx p
        (mem_chart_source Plane x))
  let L := B.imageHomeomorph h
  have sub : L.A ⊆ interior B.A := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases hxi : x ∈ interior B.A
    · apply interior_mono (mapsTo_iff_image_subset.mp hb)
      rw [← h.image_interior]
      exact mem_image_of_mem h hxi
    · exact hf ⟨subset_closure hx,hxi⟩
  refine ⟨L,sub,fun x hx => ?_⟩
  by_contra n
  have f := off x n
  have i : x ∈ interior B.A := by
    by_contra v
    exact n (bw ⟨subset_closure hx.1,v⟩)
  exact hx.2 (by
    change x ∈ interior (h '' B.A)
    rw [← h.image_interior]
    exact ⟨x,i,f⟩)

/-- The same fixed inner disk and all sufficiently near images are
trapped in arbitrarily thin two-sided bands. -/
theorem thin_cell_sandwich [CompactSpace S] [ChartedSpace Plane S]
    (O B : IsotopyCell S) (bs : B.A ⊆ interior O.A)
    {W : Set S} (wo : IsOpen W) (bw : frontier B.A ⊆ W) :
    ∃ L E : IsotopyCell S,
      L.A ⊆ interior B.A ∧ B.A ⊆ interior E.A ∧ E.A ⊆ interior O.A ∧
      E.A \ interior L.A ⊆ W ∧
      ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
        ∀ h : S ≃ₜ S, h.toContinuousMap = g →
        L.A ⊆ interior (h '' B.A) ∧ h '' B.A ⊆ interior E.A := by
  obtain ⟨L,lb,lw⟩ := thin_inner_cell B wo bw
  obtain ⟨E,be,eo,ew⟩ := thin_outer_cell O B bs wo bw
  refine ⟨L,E,lb,be,eo,?_,?_⟩
  · intro x hx
    by_cases m : x ∈ interior B.A
    · exact lw ⟨interior_subset m,hx.2⟩
    · exact ew ⟨hx.1,m⟩
  have up := ContinuousMap.eventually_mapsTo
    (f := (Homeomorph.refl S).toContinuousMap)
    (isCompact_iff_compactSpace.mpr B.e.compactSpace) isOpen_interior be
  have down := ContinuousMap.eventually_mapsTo
    (f := (Homeomorph.refl S).toContinuousMap)
    (isOpen_interior.isClosed_compl.isCompact : IsCompact (interior B.A)ᶜ)
    L.closed.isOpen_compl (fun _ h k => h (lb k))
  filter_upwards [up,down] with g gu gd h he
  subst g
  refine ⟨?_,mapsTo_iff_image_subset.mp gu⟩
  intro x hx
  rw [← h.image_interior]
  refine ⟨h.symm x,?_,h.apply_symm_apply _⟩
  by_contra n
  apply gd n
  change h (h.symm x) ∈ L.A
  rw [h.apply_symm_apply]; exact hx

open Surface.Annulus

def collarMid : I := ⟨1/2,by norm_num,by norm_num⟩

/-- The two boundary parametrizations agree after a circle
reparametrization. This supplies a single, fixed annulus chart with
the prescribed intermediate disk as its central level. -/
theorem fixed_cell_bicollar (L B O : IsotopyCell S)
    (lb : L.A ⊆ interior B.A) (bo : B.A ⊆ interior O.A) :
    ∃ a : Circle × I ≃ₜ ↥(O.A \ interior L.A),
      (∀ z t, (a (z,t)).val ∈ B.A ↔ t ≤ collarMid) ∧
      frontier B.A = annulusLevel a collarMid := by
  let U := B.A \ interior L.A
  let V := O.A \ interior B.A
  obtain ⟨e,e0,e1⟩ := nested_cell_annulus B L lb
  obtain ⟨f,f0,f1⟩ := nested_cell_annulus O B bo
  have param (A : Set S) (g : Circle × I ≃ₜ A) (t : I) :
      ∃ k : Circle ≃ₜ ↥(annulusLevel g t),
        ∀ z, (k z).val = (g (z,t)).val := by
    let p (z : Circle) := (g (z,t)).val
    have cp : Continuous p := continuous_subtypeVal.comp
      (g.continuous.comp (continuous_id.prodMk continuous_const))
    have ip : Injective p := fun _ _ h => congrArg Prod.fst (g.injective (Subtype.ext h))
    exact ⟨(cp.isClosedEmbedding ip).isEmbedding.toHomeomorph,fun _ => rfl⟩
  obtain ⟨u,eu⟩ := param U e 1
  obtain ⟨v,ev⟩ := param V f 0
  let k := (u.trans (Homeomorph.setCongr (e1.symm.trans f0))).trans v.symm
  have seam (z : Circle) : (e (z,1)).val = (f (k z,0)).val := by
    rw [← eu,← ev]
    change (u z).val = (v (v.symm ((Homeomorph.setCongr (e1.symm.trans f0)) (u z)))).val
    rw [v.apply_symm_apply]; rfl
  let p : C(Circle,S) := ⟨fun z => (e (z,0)).val,
    continuous_subtypeVal.comp (e.continuous.comp (continuous_id.prodMk continuous_const))⟩
  let m : C(Circle,S) := ⟨fun z => (e (z,1)).val,
    continuous_subtypeVal.comp (e.continuous.comp (continuous_id.prodMk continuous_const))⟩
  let q : C(Circle,S) := ⟨fun z => (f (k z,1)).val,
    continuous_subtypeVal.comp (f.continuous.comp (k.continuous.prodMk continuous_const))⟩
  let H : p.Homotopy m := {
    toFun := fun z => (e (z.2,z.1)).val
    continuous_toFun := continuous_subtypeVal.comp (e.continuous.comp continuous_swap)
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  let K : m.Homotopy q := {
    toFun := fun z => (f (k z.2,z.1)).val
    continuous_toFun := continuous_subtypeVal.comp
      (f.continuous.comp ((k.continuous.comp continuous_snd).prodMk continuous_fst))
    map_zero_left := fun z => (seam z).symm
    map_one_left := fun _ => rfl }
  let a (z : Circle × I) := (H.trans K) (z.2,z.1)
  have ca : Continuous a := (H.trans K).continuous.comp continuous_swap
  have spec (z : Circle) (t : I) :
      (∃ u : I, u.val = 2*t.val ∧ t ≤ collarMid ∧ a (z,t) = (e (z,u)).val) ∨
      (∃ u : I, u.val = 2*t.val-1 ∧ collarMid < t ∧ a (z,t) = (f (k z,u)).val) := by
    unfold a
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · exact Or.inl ⟨⟨2*t.val,by constructor <;> linarith [t.property.1]⟩,rfl,h,rfl⟩
    · exact Or.inr ⟨⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩,rfl,lt_of_not_ge h,rfl⟩
  have cross {z w : Circle} {s t : I} (h : (e (z,s)).val = (f (k w,t)).val) : t = 0 := by
    have b : (f (k w,t)).val ∈ frontier B.A := by
      rw [B.closed.frontier_eq]
      exact ⟨h ▸ (e (z,s)).property.1,(f (k w,t)).property.2⟩
    obtain ⟨z',hz⟩ := (f0 ▸ b : (f (k w,t)).val ∈ annulusLevel f 0)
    exact (congrArg Prod.snd (f.injective (Subtype.ext hz))).symm
  have ia : Injective a := by
    rintro ⟨z,s⟩ ⟨w,t⟩ h
    rcases spec z s with ⟨g,hg,hs,eg⟩|⟨g,hg,hs,eg⟩ <;>
      rcases spec w t with ⟨l,hl,ht,el⟩|⟨l,hl,ht,el⟩ <;> rw [eg,el] at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.injective (Subtype.ext h))
      exact Prod.ext rfl (Subtype.ext (by linarith))
    · have m := congrArg Subtype.val (cross h)
      change l.val = 0 at m
      change (1:ℝ)/2 < t.val at ht
      exfalso
      exact (by linarith : False)
    · have m := congrArg Subtype.val (cross h.symm)
      change g.val = 0 at m
      change (1:ℝ)/2 < s.val at hs
      exfalso
      exact (by linarith : False)
    · obtain ⟨eq,rfl⟩ := Prod.mk.inj (f.injective (Subtype.ext h))
      exact Prod.ext (k.injective eq) (Subtype.ext (by linarith))
  have bm (z : Circle) (t : I) : a (z,t) ∈ B.A ↔ t ≤ collarMid := by
    rcases spec z t with ⟨w,hw,ht,h⟩|⟨w,hw,ht,h⟩
    · exact iff_of_true (h ▸ (e (z,w)).property.1) ht
    · refine iff_of_false ?_ (not_le.mpr ht)
      intro mem
      have b : (f (k z,w)).val ∈ frontier B.A := by
        rw [B.closed.frontier_eq]
        exact ⟨h.symm ▸ mem,(f (k z,w)).property.2⟩
      obtain ⟨z',hz⟩ := (f0 ▸ b : (f (k z,w)).val ∈ annulusLevel f 0)
      have m := congrArg Prod.snd (f.injective (Subtype.ext hz))
      have eq : w.val = 0 := congrArg Subtype.val m.symm
      change (1:ℝ)/2 < t.val at ht
      linarith
  have ran : range a = O.A \ interior L.A := by
    ext x
    constructor
    · rintro ⟨⟨z,t⟩,rfl⟩
      rcases spec z t with ⟨w,_,_,h⟩|⟨w,_,_,h⟩
      · rw [h]; exact ⟨interior_subset (bo (e (z,w)).property.1),(e (z,w)).property.2⟩
      · rw [h]; exact ⟨(f (k z,w)).property.1,fun mem =>
          (f (k z,w)).property.2 (lb (interior_subset mem))⟩
    · rintro ⟨xo,xl⟩
      by_cases xb : x ∈ B.A
      · obtain ⟨⟨z,t⟩,hz⟩ := e.surjective ⟨x,xb,xl⟩
        let s : I := ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
        refine ⟨(z,s),?_⟩
        rcases spec z s with ⟨w,hw,_,h⟩|⟨w,hw,ht,_⟩
        · rw [h,show w = t by apply Subtype.ext; dsimp [s] at hw; linarith,hz]
        · have m := t.property.2
          change 1/2 < t.val/2 at ht
          linarith
      · obtain ⟨⟨z,t⟩,hz⟩ := f.surjective ⟨x,xo,fun m => xb (interior_subset m)⟩
        have t0 : t ≠ 0 := by
          intro h
          subst t
          exact xb (B.closed.closure_subset (f0.symm.subset ⟨z,congrArg Subtype.val hz⟩).1)
        let s : I := ⟨(t.val+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
        have pos : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => t0 (Subtype.ext e.symm))
        refine ⟨(k.symm z,s),?_⟩
        rcases spec (k.symm z) s with ⟨w,hw,ht,_⟩|⟨w,hw,_,h⟩
        · change (t.val+1)/2 ≤ 1/2 at ht
          linarith
        · rw [h,k.apply_symm_apply,show w = t by apply Subtype.ext; dsimp [s] at hw; linarith,hz]
  let A := (ca.isClosedEmbedding ia).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ran)
  refine ⟨A,bm,?_⟩
  have eq (z : Circle) : a (z,collarMid) = (e (z,1)).val := by
    rcases spec z collarMid with ⟨w,hw,_,h⟩|⟨_,_,ht,_⟩
    · rw [h,show w = 1 by apply Subtype.ext; norm_num [collarMid] at hw ⊢; exact hw]
    · exact (lt_irrefl _ ht).elim
  rw [e1]
  exact congrArg range (funext fun z => (eq z).symm)

/-- Map the fixed middle disk to an exact level of its fixed annulus
chart, using the existing endpoint-fixed interval deformation. -/
theorem level_cell [ChartedSpace Plane S] (L B O : IsotopyCell S)
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (bm : ∀ z t, (a (z,t)).val ∈ B.A ↔ t ≤ collarMid)
    (mid : frontier B.A = annulusLevel a collarMid)
    (t : I) (tp : 0 < t.val) (tl : t.val < 1) :
    ∃ E : IsotopyCell S,
      (∀ z s, (a (z,s)).val ∈ E.A ↔ s ≤ t) ∧
      (∀ x ∉ (O.A \ interior L.A), x ∈ E.A ↔ x ∈ B.A) ∧
      frontier E.A = annulusLevel a t := by
  obtain ⟨H,_,edge,ht,home⟩ := interval_slide collarMid t
    (by norm_num [collarMid]) (by norm_num [collarMid]) tp tl
  let j := (home 1).homeomorph _
  have j0 : j 0 = 0 := (edge 1).1
  have j1 : j 1 = 1 := (edge 1).2
  have jm : j collarMid = t := ht
  have mono : StrictMono j := by
    rcases j.continuous.strictMono_of_inj_boundedOrder' j.injective with m|m
    · exact m
    · have bad := m (show (0:I) < 1 from zero_lt_one)
      rw [j0,j1] at bad
      exact (not_lt_of_ge (zero_le_one : (0:I) ≤ 1) bad).elim
  let A := O.A \ interior L.A
  let g : A ≃ₜ A := a.symm.trans (((Homeomorph.refl Circle).prodCongr j).trans a)
  have ge (z : Circle) (s : I) : g (a (z,s)) = a (z,j s) := by simp [g]
  have bd (x : A) (hx : x.val ∈ frontier A) : g x = x := by
    obtain ⟨⟨z,s⟩,rfl⟩ := a.surjective x
    rcases surface_annulus_frontier a (a (z,s)) hx with h|h
    · rw [a.symm_apply_apply] at h
      change s = 0 at h
      rw [ge,h,j0]
    · rw [a.symm_apply_apply] at h
      change s = 1 at h
      rw [ge,h,j1]
  obtain ⟨u,ue,off⟩ := extend_closed_homeomorph
    (isCompact_iff_compactSpace.mpr a.compactSpace).isClosed g bd
  have onLevel (z : Circle) (s : I) : u (a (z,s)).val = (a (z,j s)).val := by
    rw [ue,ge]
  let E := B.imageHomeomorph u
  refine ⟨E,?_,?_,?_⟩
  · intro z s
    have eq : u (a (z,j.symm s)).val = (a (z,s)).val := by rw [onLevel,j.apply_symm_apply]
    change (a (z,s)).val ∈ u '' B.A ↔ _
    rw [← eq,u.injective.mem_set_image,bm,← jm,← mono.le_iff_le,j.apply_symm_apply]
  · intro x hx
    change x ∈ u '' B.A ↔ _
    nth_rw 1 [← off x hx]
    exact u.injective.mem_set_image
  · change frontier (u '' B.A) = _
    rw [← u.image_frontier,mid]
    ext x
    constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      exact ⟨z,by rw [onLevel,jm]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,⟨z,rfl⟩,by rw [onLevel,jm]⟩

/-- A narrow band of the fixed collar traps both the fixed disk and
the moved disk. Both surrounding boundaries are exact coordinate levels. -/
theorem level_sandwich [CompactSpace S] [ChartedSpace Plane S] (L B O : IsotopyCell S)
    (bo : B.A ⊆ interior O.A)
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (bm : ∀ z t, (a (z,t)).val ∈ B.A ↔ t ≤ collarMid)
    (mid : frontier B.A = annulusLevel a collarMid)
    (l u : I) (lp : 0 < l.val) (lm : l < collarMid) (mu : collarMid < u) (ul : u.val < 1) :
    ∃ C E : IsotopyCell S,
      C.A ⊆ interior B.A ∧ B.A ⊆ interior E.A ∧ E.A ⊆ interior O.A ∧
      frontier C.A = annulusLevel a l ∧ frontier E.A = annulusLevel a u ∧
      (∀ z s, (a (z,s)).val ∈ C.A ↔ s ≤ l) ∧
      (∀ z s, (a (z,s)).val ∈ E.A ↔ s ≤ u) ∧
      E.A \ interior C.A = (fun z => (a z).val) '' (univ ×ˢ Icc l u) ∧
      ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
        ∀ h : S ≃ₜ S, h.toContinuousMap = g →
        C.A ⊆ interior (h '' B.A) ∧ h '' B.A ⊆ interior E.A := by
  let A := O.A \ interior L.A
  obtain ⟨C,cm,co,cf⟩ := level_cell L B O a bm mid l lp
    (lt_trans lm (show collarMid.val < 1 by norm_num [collarMid]))
  obtain ⟨E,em,eo,ef⟩ := level_cell L B O a bm mid u
    (lt_trans (by norm_num [collarMid] : 0 < collarMid.val) mu) ul
  have lev (s t : I) (z : Circle) :
      (a (z,s)).val ∈ annulusLevel a t ↔ s = t := by
    constructor
    · rintro ⟨w,hw⟩
      exact (congrArg Prod.snd (a.injective (Subtype.ext hw))).symm
    · rintro rfl
      exact mem_range_self z
  have inC (z : Circle) (s : I) : (a (z,s)).val ∈ interior C.A ↔ s < l := by
    have e : interior C.A = C.A \ frontier C.A := by rw [C.closed.frontier_eq]; exact sdiff_sdiff_cancel_left interior_subset |>.symm
    rw [e,Set.mem_sdiff,cm,cf,lev]
    exact ⟨fun h => lt_of_le_of_ne h.1 h.2,fun h => ⟨h.le,h.ne⟩⟩
  have inB (z : Circle) (s : I) : (a (z,s)).val ∈ interior B.A ↔ s < collarMid := by
    have e : interior B.A = B.A \ frontier B.A := by rw [B.closed.frontier_eq]; exact sdiff_sdiff_cancel_left interior_subset |>.symm
    rw [e,Set.mem_sdiff,bm,mid,lev]
    exact ⟨fun h => lt_of_le_of_ne h.1 h.2,fun h => ⟨h.le,h.ne⟩⟩
  have inE (z : Circle) (s : I) : (a (z,s)).val ∈ interior E.A ↔ s < u := by
    have e : interior E.A = E.A \ frontier E.A := by rw [E.closed.frontier_eq]; exact sdiff_sdiff_cancel_left interior_subset |>.symm
    rw [e,Set.mem_sdiff,em,ef,lev]
    exact ⟨fun h => lt_of_le_of_ne h.1 h.2,fun h => ⟨h.le,h.ne⟩⟩
  have ab (s : I) : annulusLevel a s ⊆ A := by
    rintro _ ⟨z,rfl⟩; exact (a (z,s)).property
  have into {D : IsotopyCell S} (e : frontier D.A ⊆ A) {x : S}
      (hx : x ∈ D.A) (out : x ∉ A) : x ∈ interior D.A := by
    by_contra n
    exact out (e ⟨subset_closure hx,n⟩)
  have cb : C.A ⊆ interior B.A := by
    intro x hx
    by_cases b : x ∈ A
    · obtain ⟨⟨z,s⟩,hs⟩ := a.surjective ⟨x,b⟩
      have eq : (a (z,s)).val = x := congrArg Subtype.val hs
      rw [← eq] at hx ⊢
      exact (inB z s).mpr (((cm z s).mp hx).trans_lt lm)
    · exact into (mid.symm ▸ ab collarMid) ((co x b).mp hx) b
  have be : B.A ⊆ interior E.A := by
    intro x hx
    by_cases b : x ∈ A
    · obtain ⟨⟨z,s⟩,hs⟩ := a.surjective ⟨x,b⟩
      have eq : (a (z,s)).val = x := congrArg Subtype.val hs
      rw [← eq] at hx ⊢
      exact (inE z s).mpr (((bm z s).mp hx).trans_lt mu)
    · exact into (ef.symm ▸ ab u) ((eo x b).mpr hx) b
  have eO : E.A ⊆ interior O.A := by
    intro x hx
    by_cases b : x ∈ A
    · obtain ⟨⟨z,s⟩,hs⟩ := a.surjective ⟨x,b⟩
      have eq : (a (z,s)).val = x := congrArg Subtype.val hs
      rw [← eq] at hx ⊢
      by_contra n
      have front : (a (z,s)).val ∈ frontier A := by
        refine ⟨subset_closure (a (z,s)).property,?_⟩
        exact fun m => n (interior_mono sdiff_subset m)
      rcases surface_annulus_frontier a (a (z,s)) front with e|e
      · have s0 : s = 0 := by simpa using e
        rw [s0] at n
        exact n (bo ((bm z 0).mpr (by norm_num [collarMid])))
      · have s1 : s = 1 := by simpa using e
        have con := (em z s).mp hx
        rw [s1] at con
        exact (not_le_of_gt ul) con
    · exact bo ((eo x b).mp hx)
  refine ⟨C,E,cb,be,eO,cf,ef,cm,em,?_,?_⟩
  · ext x
    constructor
    · intro hx
      have b : x ∈ A := by
        by_contra n
        exact hx.2 (into (cf.symm ▸ ab l) ((co x n).mpr ((eo x n).mp hx.1)) n)
      obtain ⟨⟨z,s⟩,hs⟩ := a.surjective ⟨x,b⟩
      have eq : (a (z,s)).val = x := congrArg Subtype.val hs
      rw [← eq] at hx
      exact ⟨(z,s),⟨mem_univ _,⟨le_of_not_gt (mt (inC z s).mpr hx.2), (em z s).mp hx.1⟩⟩,eq⟩
    · rintro ⟨⟨z,s⟩,hz,rfl⟩
      exact ⟨(em z s).mpr hz.2.2,fun h => (not_lt_of_ge hz.2.1) ((inC z s).mp h)⟩
  have up := ContinuousMap.eventually_mapsTo
    (f := (Homeomorph.refl S).toContinuousMap)
    (isCompact_iff_compactSpace.mpr B.e.compactSpace) isOpen_interior be
  have down := ContinuousMap.eventually_mapsTo
    (f := (Homeomorph.refl S).toContinuousMap)
    (isOpen_interior.isClosed_compl.isCompact : IsCompact (interior B.A)ᶜ)
    C.closed.isOpen_compl (fun _ h k => h (cb k))
  filter_upwards [up,down] with g gu gd h he
  subst g
  refine ⟨?_,mapsTo_iff_image_subset.mp gu⟩
  intro x hx
  rw [← h.image_interior]
  refine ⟨h.symm x,?_,h.apply_symm_apply _⟩
  by_contra n
  apply gd n
  change h (h.symm x) ∈ C.A
  rw [h.apply_symm_apply]; exact hx

/- In a thin exact-level band no additional radial estimates on the
individual Jordan faces are needed. The incidence with the core disk
automatically confines every noncore face to the band. -/
omit [T2Space S] in
def JordanPartitionBase.in_thin_band
    {L C B E O : IsotopyCell S} {h : S ≃ₜ S}
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (J : JordanPartitionBase E B h)
    (cb : C.A ⊆ interior B.A) (ch : C.A ⊆ interior (h '' B.A))
    (l u : I) (r : ℝ) (width : u.val - l.val ≤ r)
    (band : E.A \ interior C.A = (fun z => (a z).val) '' (univ ×ˢ Icc l u))
    (ang : ∀ i, i ≠ J.core → ∀ z w : Circle × I,
      (a z).val ∈ (J.D i).A → (a w).val ∈ (J.E i).A → dist z.1 w.1 ≤ r) :
    JordanPartition E B h (fun z => (a z).val) r := by
  refine ⟨J,?_⟩
  intro i hi x hx y hy
  have Dsub : (J.D i).A ⊆ E.A := fun _ m => J.src ▸ mem_iUnion.mpr ⟨i,m⟩
  have Esub : (J.E i).A ⊆ E.A := fun _ m => J.dst ▸ mem_iUnion.mpr ⟨i,m⟩
  have xband : x ∈ E.A \ interior C.A := by
    refine ⟨Dsub hx,fun n => ?_⟩
    have m : x ∈ interior (J.D J.core).A := by rw [J.inner]; exact ch (interior_subset n)
    exact (J.sd J.core i (Ne.symm hi) ⟨interior_subset m,hx⟩).2 m
  have yband : y ∈ E.A \ interior C.A := by
    refine ⟨Esub hy,fun n => ?_⟩
    have m : y ∈ interior (J.E J.core).A := by rw [J.target]; exact cb (interior_subset n)
    exact (J.se J.core i (Ne.symm hi) ⟨interior_subset m,hy⟩).2 m
  obtain ⟨z,hz,rfl⟩ := band.subset xband
  obtain ⟨w,hw,rfl⟩ := band.subset yband
  refine ⟨z,w,rfl,rfl,ang i hi z w hx hy,?_⟩
  change |z.2.val-w.2.val| ≤ r
  have zl : l.val ≤ z.2.val := hz.2.1
  have zu : z.2.val ≤ u.val := hz.2.2
  have wl : l.val ≤ w.2.val := hw.2.1
  have wu : w.2.val ≤ u.val := hw.2.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Unlike the full-annulus condition, the support here may shrink
with the tolerance, while the prescribed corrected disk and the common
chart remain fixed. Outside that support the extension is the identity. -/
def ThinPartitionControl (O B : IsotopyCell S) (a : Circle × I → S) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g →
      ∃ E : IsotopyCell S, E.A ⊆ interior O.A ∧ Nonempty (JordanPartition E B h a r)

theorem smallCorrection_of_thin_partitions (O B : IsotopyCell S)
    {P : Set S} (cin : (O.e diskCenter).val ∈ B.A)
    (marks : ∀ z : O.A, z.val ∈ P → O.e.symm z = diskCenter)
    (a : Circle × I → S) (ca : Continuous a) (ctrl : ThinPartitionControl O B a) :
    SmallCorrection P O.A B.A := by
  apply smallCorrection_of_annular_tests O B cin marks
  intro J inst D U dc uo du
  obtain ⟨r,rp,rl,F,cover,ev⟩ := sector_tests a ca D U dc uo du
  have close : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ j, MapsTo g (D j) (U j) := eventually_all.mpr fun j =>
    ContinuousMap.eventually_mapsTo (dc j) (uo j) (du j)
  filter_upwards [ev,ctrl r rp rl,close] with g ge gc gu h he
  subst g
  obtain ⟨E,sub,⟨p⟩⟩ := gc h rfl
  obtain ⟨inc,e,ef,ei,move⟩ := p.extension
  let v := (E.e.symm.trans e).trans E.e
  have ve (x : E.A) : (v x).val = (E.e (e (E.e.symm x))).val := rfl
  have vf (x : E.A) (hx : x.val ∈ frontier E.A) : v x = x := by
    obtain ⟨z,rfl⟩ := E.e.surjective x
    change E.e (e (E.e.symm (E.e z))) = E.e z
    rw [E.e.symm_apply_apply,ef z ((E.boundary z).mp hx)]
  obtain ⟨V,Vf,Vi,Vo⟩ := extend_smaller_cell O E sub v vf
  let f := (O.e.trans V).trans O.e.symm
  have eq (z : UnitDisk) : O.e (f z) = V (O.e z) := O.e.apply_symm_apply _
  have m : MapsTo h B.A O.A := fun x hx => interior_subset (sub (inc hx))
  have inside (x : S) (hx : h x ∈ E.A) :
      (O.e (f (O.e.symm ⟨h x,interior_subset (sub hx)⟩))).val =
        (E.e (e (E.e.symm ⟨h x,hx⟩))).val := by
    rw [eq,O.e.apply_symm_apply]
    exact Vi ⟨h x,hx⟩
  refine ⟨m,f,?_,?_,?_⟩
  · intro z hz
    apply O.e.injective
    rw [eq,Vf _ ((O.boundary z).mpr hz)]
  · intro x hx
    exact (inside x (inc hx)).trans (ei x hx)
  · intro j x xd xb xo
    by_cases k : h x ∈ E.A
    · by_cases int : h x ∈ interior E.A
      · obtain ⟨z,w,ez,ew,ang,rad⟩ := move x xb int
        rw [inside x k]
        obtain ⟨p,hp,near⟩ := cover z
        have d : dist w z ≤ r := by rw [dist_comm,Prod.dist_eq]; exact max_le ang rad
        exact ge j x xd p hp ⟨z,mem_closedBall.mpr (by linarith),ez⟩
          ⟨w,mem_closedBall.mpr (by linarith [dist_triangle w z p]),ew⟩
      · rw [inside x k,← ve,vf ⟨h x,k⟩ ⟨subset_closure k,int⟩]
        exact gu j xd
    · rw [eq,O.e.apply_symm_apply,Vo _ k]
      exact gu j xd

/-- Angular confinement of a closed cell follows from confinement
of its boundary. A radial fiber at a forbidden angle cannot meet
the cell: it misses the frontier and reaches a point outside the cell. -/
theorem cell_angle_of_frontier {L O D E : IsotopyCell S}
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (sub : D.A ⊆ E.A) (u : I) (ul : u < 1)
    (em : ∀ z s, (a (z,s)).val ∈ E.A ↔ s ≤ u)
    (K : Set Circle)
    (bd : ∀ z : Circle × I, (a z).val ∈ frontier D.A → z.1 ∈ K)
    (z : Circle × I) (hz : (a z).val ∈ D.A) : z.1 ∈ K := by
  by_contra n
  let p (s : I) := (a (z.1,s)).val
  have cp : Continuous p := continuous_subtypeVal.comp
    (a.continuous.comp (continuous_const.prodMk continuous_id))
  have no : Disjoint (range p) (frontier D.A) := by
    apply disjoint_left.mpr
    rintro x ⟨s,rfl⟩ h
    exact n (bd (z.1,s) h)
  have outside : p 1 ∉ D.A := fun m => ul.not_ge ((em _ _).mp (sub m))
  have cover : range p ⊆ D.Aᶜ ∪ interior D.A := by
    intro x hx
    by_cases m : x ∈ D.A
    · exact Or.inr (by by_contra v; exact disjoint_left.mp no hx ⟨subset_closure m,v⟩)
    · exact Or.inl m
  have all := (isPreconnected_range cp).subset_left_of_subset_union
    D.closed.isOpen_compl isOpen_interior
    (disjoint_left.mpr fun _ h k => h (interior_subset k)) cover ⟨_,mem_range_self 1,outside⟩
  exact all (mem_range_self z.2) hz

/-- Only the boundaries of corresponding sectors need to be checked
against a small angular window. This constructs the original size
controlled JordanPartition from that data. -/
def JordanPartitionBase.of_thin_boundary_windows
    {L C B E O : IsotopyCell S} {h : S ≃ₜ S}
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (J : JordanPartitionBase E B h)
    (cb : C.A ⊆ interior B.A) (ch : C.A ⊆ interior (h '' B.A))
    (l u : I) (r : ℝ) (width : u.val-l.val ≤ r) (ul : u < 1)
    (em : ∀ z s, (a (z,s)).val ∈ E.A ↔ s ≤ u)
    (band : E.A \ interior C.A = (fun z => (a z).val) '' (univ ×ˢ Icc l u))
    (K : J.ι → Set Circle)
    (diam : ∀ i, i ≠ J.core → ∀ z ∈ K i, ∀ w ∈ K i, dist z w ≤ r)
    (bdD : ∀ i, i ≠ J.core → ∀ z : Circle × I,
      (a z).val ∈ frontier (J.D i).A → z.1 ∈ K i)
    (bdE : ∀ i, i ≠ J.core → ∀ z : Circle × I,
      (a z).val ∈ frontier (J.E i).A → z.1 ∈ K i) :
    JordanPartition E B h (fun z => (a z).val) r :=
  J.in_thin_band a cb ch l u r width band (fun i hi z w hz hw =>
    diam i hi z.1
      (cell_angle_of_frontier a (fun _ m => J.src ▸ mem_iUnion.mpr ⟨i,m⟩)
        u ul em (K i) (bdD i hi) z hz)
      w.1
      (cell_angle_of_frontier a (fun _ m => J.dst ▸ mem_iUnion.mpr ⟨i,m⟩)
        u ul em (K i) (bdE i hi) w hw))

/-- Each ray inside the fixed chart has a last contact with the
moving disk. The remaining segment is a proper crosscut to the
unchanged outer level, even if the moving boundary oscillates. -/
theorem last_level_contact {L O C E M : IsotopyCell S}
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (l u : I) (lu : l < u)
    (cm : ∀ z : Circle, (a (z,l)).val ∈ C.A)
    (ch : C.A ⊆ interior M.A) (he : M.A ⊆ interior E.A)
    (ef : frontier E.A = annulusLevel a u) :
    ∃ b : Circle → I, ∀ z, l ≤ b z ∧ b z < u ∧
      (a (z,b z)).val ∈ frontier M.A ∧
      ∀ t, b z < t → t ≤ u → (a (z,t)).val ∉ M.A := by
  suffices ∀ z : Circle, ∃ b : I, l ≤ b ∧ b < u ∧
      (a (z,b)).val ∈ frontier M.A ∧
      ∀ t, b < t → t ≤ u → (a (z,t)).val ∉ M.A from Classical.axiomOfChoice this
  intro z
  let p (s : I) := (a (z,s)).val
  have cp : Continuous p := continuous_subtypeVal.comp
    (a.continuous.comp (continuous_const.prodMk continuous_id))
  let T := Icc l u ∩ p ⁻¹' M.A
  have cl : IsClosed T := isClosed_Icc.inter (M.closed.preimage cp)
  obtain ⟨b,hb,max⟩ := cl.isCompact.exists_isGreatest
    ⟨l,⟨le_rfl,lu.le⟩,(show p l ∈ M.A from interior_subset (ch (cm z)))⟩
  have lt : b < u := by
    refine lt_of_le_of_ne hb.1.2 ?_
    intro eq
    have m : p u ∈ M.A := eq ▸ hb.2
    exact (ef.symm.subset (mem_range_self z)).2 (he m)
  have no (s : I) (hs : b < s) (hu : s ≤ u) : p s ∉ M.A :=
    fun m => hs.not_ge (max ⟨⟨hb.1.1.trans hs.le,hu⟩,m⟩)
  have front : p b ∈ frontier M.A := by
    apply cp.frontier_preimage_subset
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hb.2,closure_mono (s := Ioc b u) (fun t ht => no t ht.1 ht.2) ?_⟩
    rw [closure_Ioc lt.ne]
    exact ⟨le_rfl,lt.le⟩
  exact ⟨b,hb.1.1,lt,front,no⟩

/-- The last contacts on distinct angles define disjoint proper
radial arcs, terminating on the exact outer level. -/
theorem level_contact_seams {L O C E M : IsotopyCell S}
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (l u : I) (lu : l < u)
    (cm : ∀ z : Circle, (a (z,l)).val ∈ C.A)
    (ch : C.A ⊆ interior M.A) (he : M.A ⊆ interior E.A)
    (em : ∀ z s, (a (z,s)).val ∈ E.A ↔ s ≤ u)
    (ef : frontier E.A = annulusLevel a u) :
    ∃ (b : Circle → I)
      (p : ∀ z : Circle, Path (a (z,b z)).val (a (z,u)).val),
      (∀ z, l ≤ b z ∧ b z < u ∧ (a (z,b z)).val ∈ frontier M.A) ∧
      (∀ z, Injective (p z)) ∧
      (∀ z w, z ≠ w → Disjoint (range (p z)) (range (p w))) ∧
      (∀ z s, 0 < s → s < 1 → p z s ∈ interior E.A \ M.A) ∧
      (∀ z, range (p z) = (fun w => (a w).val) '' ({z} ×ˢ Icc (b z) u)) := by
  obtain ⟨b,hb⟩ := last_level_contact a l u lu cm ch he ef
  let p (z : Circle) : Path (a (z,b z)).val (a (z,u)).val := {
    toFun := fun t => (a (z,Icc.convexComb (b z) u t)).val
    continuous_toFun := continuous_subtypeVal.comp (a.continuous.comp
      (continuous_const.prodMk (Icc.continuous_convexComb _ _)))
    source' := by rw [Icc.convexComb_zero]
    target' := by rw [Icc.convexComb_one] }
  have value (z : Circle) (t : I) :
      (Icc.convexComb (b z) u t).val = (b z).val + (u.val-(b z).val)*t.val := by
    rw [Icc.coe_convexComb]
    ring
  refine ⟨b,p,fun z => ⟨(hb z).1,(hb z).2.1,(hb z).2.2.1⟩,?_,?_,?_,?_⟩
  · intro z t s eq
    have h := congrArg (fun w : Circle × I => w.2.val)
      (a.injective (Subtype.ext eq))
    change (Icc.convexComb (b z) u t).val = (Icc.convexComb (b z) u s).val at h
    rw [value,value] at h
    exact Subtype.ext (mul_left_cancel₀ (sub_pos.mpr (show (b z).val < u.val from (hb z).2.1)).ne' (add_left_cancel h))
  · intro z w ne
    refine disjoint_left.mpr ?_
    rintro x ⟨t,rfl⟩ ⟨s,eq⟩
    exact ne ((congrArg Prod.fst (a.injective (Subtype.ext eq))).symm)
  · intro z t tp tl
    let v := Icc.convexComb (b z) u t
    have vp : b z < v := by
      change (b z).val < v.val
      rw [value]
      linarith [mul_pos (sub_pos.mpr (show (b z).val < u.val from (hb z).2.1)) (show 0 < t.val from tp)]
    have vl : v < u := by
      change v.val < u.val
      rw [value]
      have e := mul_pos (sub_pos.mpr (show (b z).val < u.val from (hb z).2.1)) (show 0 < 1-t.val from sub_pos.mpr tl)
      linarith
    have mem : (a (z,v)).val ∈ E.A := (em z v).mpr vl.le
    have interior : (a (z,v)).val ∈ interior E.A := by
      by_contra n
      obtain ⟨w,hw⟩ := ef.subset (show (a (z,v)).val ∈ frontier E.A from ⟨subset_closure mem,n⟩)
      exact vl.ne (congrArg Prod.snd (a.injective (Subtype.ext hw))).symm
    exact ⟨interior,(hb z).2.2.2 v vp vl.le⟩
  · intro z
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      refine ⟨(z,Icc.convexComb (b z) u t),⟨rfl,?_⟩,rfl⟩
      constructor
      · change (b z).val ≤ (Icc.convexComb (b z) u t).val
        rw [value]
        linarith [mul_nonneg (sub_nonneg.mpr (show (b z).val ≤ u.val from (hb z).2.1.le)) t.property.1]
      · change (Icc.convexComb (b z) u t).val ≤ u.val
        rw [value]
        nlinarith [mul_nonneg (sub_nonneg.mpr (show (b z).val ≤ u.val from (hb z).2.1.le)) (sub_nonneg.mpr t.property.2)]
    · rintro ⟨⟨w,s⟩,⟨hw,hs⟩,rfl⟩
      change w = z at hw
      subst w
      let t : I := ⟨(s.val-(b z).val)/(u.val-(b z).val),
        div_nonneg (sub_nonneg.mpr (show (b z).val ≤ s.val from hs.1)) (sub_nonneg.mpr (show (b z).val ≤ u.val from (hb z).2.1.le)),
        (div_le_one (sub_pos.mpr (show (b z).val < u.val from (hb z).2.1))).mpr (by linarith [show s.val ≤ u.val from hs.2])⟩
      refine ⟨t,?_⟩
      change (a (z,Icc.convexComb (b z) u t)).val = (a (z,s)).val
      congr 2
      refine Prod.ext (show z = z from rfl) ?_
      apply Subtype.ext
      rw [value]
      dsimp [t]
      field_simp [(sub_pos.mpr (show (b z).val < u.val from (hb z).2.1)).ne']
      ring

/- Moving the endpoints changes the angle of a target seam only
within its assigned window. Strict radial increase gives injectivity,
with no regularity assumption on the angular path. -/
omit [T2Space S] in
theorem target_seams_of_windows {L O E B : IsotopyCell S} {ι : Type}
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (u : I) (mu : collarMid < u)
    (bm : ∀ z s, (a (z,s)).val ∈ B.A ↔ s ≤ collarMid)
    (em : ∀ z s, (a (z,s)).val ∈ E.A ↔ s ≤ u)
    (ef : frontier E.A = annulusLevel a u)
    (z w : ι → Circle) (K : ι → Set Circle)
    (pc : ∀ i, IsPathConnected (K i))
    (zk : ∀ i, z i ∈ K i) (wk : ∀ i, w i ∈ K i)
    (sep : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ p : ∀ i, Path (a (w i,collarMid)).val (a (z i,u)).val,
      (∀ i, Injective (p i)) ∧
      (∀ i j, i ≠ j → Disjoint (range (p i)) (range (p j))) ∧
      (∀ i s, 0 < s → s < 1 → p i s ∈ interior E.A \ B.A) ∧
      (∀ i, range (p i) ⊆ (fun z => (a z).val) '' (K i ×ˢ Icc collarMid u)) := by
  let g (i : ι) := ((pc i).joinedIn (w i) (wk i) (z i) (zk i)).somePath
  have gk (i : ι) (s : I) : g i s ∈ K i :=
    JoinedIn.somePath_mem ((pc i).joinedIn (w i) (wk i) (z i) (zk i)) s
  let v (s : I) := Icc.convexComb collarMid u s
  have eq (s : I) : (v s).val = collarMid.val + (u.val-collarMid.val)*s.val := by
    unfold v
    rw [Icc.coe_convexComb]
    ring
  have pos : 0 < u.val - collarMid.val := sub_pos.mpr mu
  let p (i : ι) : Path (a (w i,collarMid)).val (a (z i,u)).val := {
    toFun := fun s => (a (g i s,v s)).val
    continuous_toFun := continuous_subtypeVal.comp (a.continuous.comp
      ((g i).continuous.prodMk (Icc.continuous_convexComb _ _)))
    source' := by simp [v]
    target' := by simp [v] }
  refine ⟨p,?_,?_,?_,?_⟩
  · intro i s t h
    have m := congrArg (fun x : Circle × I => x.2.val) (a.injective (Subtype.ext h))
    change (v s).val = (v t).val at m
    rw [eq,eq] at m
    exact Subtype.ext (mul_left_cancel₀ pos.ne' (add_left_cancel m))
  · intro i j ne
    refine disjoint_left.mpr ?_
    rintro _ ⟨s,rfl⟩ ⟨t,h⟩
    have m := congrArg Prod.fst (a.injective (Subtype.ext h))
    change g j t = g i s at m
    exact disjoint_left.mp (sep ne) (gk i s) (m ▸ gk j t)
  · intro i s sl su
    have lo : collarMid < v s := by
      change collarMid.val < (v s).val
      rw [eq]
      linarith [mul_pos pos (show 0 < s.val from sl)]
    have hi : v s < u := by
      change (v s).val < u.val
      rw [eq]
      linarith [mul_pos pos (show 0 < 1-s.val from sub_pos.mpr su)]
    refine ⟨?_,fun h => lo.not_ge ((bm _ _).mp h)⟩
    by_contra n
    obtain ⟨q,hq⟩ := ef.subset (show (a (g i s,v s)).val ∈ frontier E.A from
      ⟨subset_closure ((em _ _).mpr hi.le),n⟩)
    exact hi.ne (congrArg Prod.snd (a.injective (Subtype.ext hq))).symm
  · intro i
    rintro _ ⟨s,rfl⟩
    refine ⟨(g i s,v s),⟨gk i s,?_⟩,rfl⟩
    constructor
    · change collarMid.val ≤ (v s).val
      rw [eq]; linarith [mul_nonneg pos.le s.property.1]
    · change (v s).val ≤ u.val
      rw [eq]; linarith [mul_nonneg pos.le (sub_nonneg.mpr s.property.2)]

/-- Uniformly for each of a finite family of selected rays, every
contact on the moving boundary pulls back into its prescribed open
angular window. The estimates are on the fixed chart, independent of
the chosen collar thickness. -/
theorem ray_contacts_in_windows {L B O : IsotopyCell S} {ι : Type} [Finite ι]
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (mid : frontier B.A = annulusLevel a collarMid)
    (z : ι → Circle) (K : ι → Set Circle)
    (ko : ∀ i, IsOpen (K i)) (zk : ∀ i, z i ∈ K i) :
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g →
      ∀ i s, (a (z i,s)).val ∈ frontier (h '' B.A) →
        ∃ w ∈ K i, h (a (w,collarMid)).val = (a (z i,s)).val := by
  let p (q : Circle × I) := (a q).val
  have cp : Continuous p := continuous_subtypeVal.comp a.continuous
  let T (i : ι) := p '' ((K i)ᶜ ×ˢ {collarMid})
  let R (i : ι) := p '' ({z i} ×ˢ (univ : Set I))
  have ev : ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ i, MapsTo g (T i) (R i)ᶜ := by
    apply eventually_all.mpr
    intro i
    have ct : IsCompact (T i) :=
      (((ko i).isClosed_compl.isCompact).prod isCompact_singleton).image cp
    have cr : IsClosed (R i) := ((isCompact_singleton.prod isCompact_univ).image cp).isClosed
    apply ContinuousMap.eventually_mapsTo ct cr.isOpen_compl
    rintro _ ⟨⟨q,t⟩,⟨hq,ht⟩,rfl⟩ ⟨⟨v,s⟩,⟨hv,hs⟩,eq⟩
    have e := congrArg Prod.fst (a.injective (Subtype.ext eq))
    exact hq (e ▸ (show v ∈ K i from (show v = z i from hv).symm ▸ zk i))
  filter_upwards [ev] with g ge h he i s hs
  subst g
  rw [← h.image_frontier,mid] at hs
  obtain ⟨_,⟨w,rfl⟩,eq⟩ := hs
  refine ⟨w,?_,eq⟩
  by_contra n
  exact ge i ⟨(w,collarMid),⟨n,rfl⟩,rfl⟩ ⟨(z i,s),⟨rfl,mem_univ _⟩,eq.symm⟩


/-- Both seam families can be chosen simultaneously, with prescribed
boundary correspondence and angular confinement in disjoint windows. -/
theorem paired_level_seams [CompactSpace S] {L C B E O : IsotopyCell S} {ι : Type} [Finite ι]
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (mid : frontier B.A = annulusLevel a collarMid)
    (bm : ∀ z s, (a (z,s)).val ∈ B.A ↔ s ≤ collarMid)
    (l u : I) (lu : l < u) (mu : collarMid < u)
    (cm : ∀ z : Circle, (a (z,l)).val ∈ C.A)
    (em : ∀ z s, (a (z,s)).val ∈ E.A ↔ s ≤ u)
    (ef : frontier E.A = annulusLevel a u)
    (z : ι → Circle) (K : ι → Set Circle)
    (ko : ∀ i, IsOpen (K i)) (pc : ∀ i, IsPathConnected (K i))
    (zk : ∀ i, z i ∈ K i) (sep : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g →
      C.A ⊆ interior (h '' B.A) → h '' B.A ⊆ interior E.A →
      ∃ (b : ι → I) (w : ι → Circle)
        (p : ∀ i, Path (a (z i,b i)).val (a (z i,u)).val)
        (q : ∀ i, Path (a (w i,collarMid)).val (a (z i,u)).val),
        (∀ i, l ≤ b i ∧ b i < u ∧ w i ∈ K i ∧
          h (a (w i,collarMid)).val = (a (z i,b i)).val) ∧
        (∀ i, Injective (p i) ∧ Injective (q i)) ∧
        (∀ i j, i ≠ j → Disjoint (range (p i)) (range (p j)) ∧
          Disjoint (range (q i)) (range (q j))) ∧
        (∀ i s, 0 < s → s < 1 →
          p i s ∈ interior E.A \ (h '' B.A) ∧ q i s ∈ interior E.A \ B.A) ∧
        ∀ i, range (p i) ∪ range (q i) ⊆
          (fun v => (a v).val) '' (K i ×ˢ Icc (min l collarMid) u) := by
  filter_upwards [ray_contacts_in_windows a mid z K ko zk] with g ge h he hc he'
  let M := B.imageHomeomorph h
  obtain ⟨b,p,hb,pi,pd,pm,pr⟩ := level_contact_seams (M := M) a l u lu cm hc he' em ef
  choose w wk we using fun i => ge h he i (b (z i)) (hb (z i)).2.2
  obtain ⟨q,qi,qd,qm,qr⟩ := target_seams_of_windows a u mu bm em ef z w K pc zk wk sep
  refine ⟨fun i => b (z i),w,fun i => p (z i),q,
    fun i => ⟨(hb _).1,(hb _).2.1,wk i,we i⟩,fun i => ⟨pi _,qi i⟩,?_,
    fun i s lo hi => ⟨pm _ s lo hi,qm i s lo hi⟩,?_⟩
  · intro i j ne
    have zz : z i ≠ z j := fun eq => disjoint_left.mp (sep ne) (zk i) (eq.symm ▸ zk j)
    exact ⟨pd _ _ zz,qd i j ne⟩
  · intro i
    apply union_subset
    · rw [pr]
      apply image_mono
      rintro ⟨v,t⟩ ⟨hv,ht⟩
      change v = z i at hv
      subst v
      exact ⟨zk i,⟨(min_le_left _ _).trans ((hb _).1.trans ht.1),ht.2⟩⟩
    · apply (qr i).trans
      apply image_mono
      intro v hv
      exact ⟨hv.1,⟨(min_le_right _ _).trans hv.2.1,hv.2.2⟩⟩


/-- This is the precise remaining local input: construct paired
boundary partitions with narrow angular windows. The collar thickness,
the radial estimates and extension to the fixed support are supplied
independently by the preceding theorems. -/
def NarrowBoundaryPartitions [CompactSpace S] (L B O : IsotopyCell S)
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A)) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
  ∀ (l u : I) (C E : IsotopyCell S),
    l < collarMid → collarMid < u → u.val-l.val ≤ r →
    C.A ⊆ interior B.A → B.A ⊆ interior E.A → E.A ⊆ interior O.A →
    frontier C.A = annulusLevel a l → frontier E.A = annulusLevel a u →
    (∀ z s, (a (z,s)).val ∈ C.A ↔ s ≤ l) →
    (∀ z s, (a (z,s)).val ∈ E.A ↔ s ≤ u) →
    ∀ᶠ g : C(S,S) in 𝓝 (Homeomorph.refl S).toContinuousMap,
      ∀ h : S ≃ₜ S, h.toContinuousMap = g →
      C.A ⊆ interior (h '' B.A) → h '' B.A ⊆ interior E.A →
      ∃ J : JordanPartitionBase E B h, ∃ K : J.ι → Set Circle,
        (∀ i, i ≠ J.core → ∀ z ∈ K i, ∀ w ∈ K i, dist z w ≤ r) ∧
        (∀ i, i ≠ J.core → ∀ z : Circle × I,
          (a z).val ∈ frontier (J.D i).A → z.1 ∈ K i) ∧
        (∀ i, i ≠ J.core → ∀ z : Circle × I,
          (a z).val ∈ frontier (J.E i).A → z.1 ∈ K i)

theorem thin_partition_control_of_narrow_boundaries [CompactSpace S] [ChartedSpace Plane S]
    (L B O : IsotopyCell S) (bo : B.A ⊆ interior O.A)
    (a : Circle × I ≃ₜ ↥(O.A \ interior L.A))
    (bm : ∀ z s, (a (z,s)).val ∈ B.A ↔ s ≤ collarMid)
    (mid : frontier B.A = annulusLevel a collarMid)
    (local' : NarrowBoundaryPartitions L B O a) :
    ThinPartitionControl O B (fun z => (a z).val) := by
  intro r rp rl
  let l : I := ⟨1/2-r/4,by constructor <;> linarith⟩
  let u : I := ⟨1/2+r/4,by constructor <;> linarith⟩
  have lp : 0 < l.val := by dsimp [l]; linarith
  have lm : l < collarMid := by change 1/2-r/4 < (1:ℝ)/2; linarith
  have mu : collarMid < u := by change (1:ℝ)/2 < 1/2+r/4; linarith
  have ul : u.val < 1 := by dsimp [u]; linarith
  have width : u.val-l.val ≤ r := by dsimp [l,u]; linarith
  obtain ⟨C,E,cb,be,eo,cf,ef,cm,em,band,ev⟩ :=
    level_sandwich L B O bo a bm mid l u lp lm mu ul
  filter_upwards [ev,local' r rp rl l u C E lm mu width cb be eo cf ef cm em] with g ge gc h he
  obtain ⟨ch,he'⟩ := ge h he
  obtain ⟨J,K,diam,bdD,bdE⟩ := gc h he ch he'
  exact ⟨E,eo,⟨J.of_thin_boundary_windows a cb ch l u r width ul em band K diam bdD bdE⟩⟩

theorem smallCorrection_of_narrow_boundaries [CompactSpace S] [ChartedSpace Plane S]
    (B O : IsotopyCell S) (bo : B.A ⊆ interior O.A)
    {P : Set S} (cin : (O.e diskCenter).val ∈ B.A)
    (marks : ∀ z : O.A, z.val ∈ P → O.e.symm z = diskCenter)
    (construct : ∀ (L : IsotopyCell S) (a : Circle × I ≃ₜ ↥(O.A \ interior L.A)),
      L.A ⊆ interior B.A →
      (∀ z s, (a (z,s)).val ∈ B.A ↔ s ≤ collarMid) →
      frontier B.A = annulusLevel a collarMid →
      NarrowBoundaryPartitions L B O a) :
    SmallCorrection P O.A B.A := by
  obtain ⟨L,lb,_⟩ := thin_inner_cell B isOpen_univ (subset_univ _)
  obtain ⟨a,bm,mid⟩ := fixed_cell_bicollar L B O lb bo
  exact smallCorrection_of_thin_partitions O B cin marks _ (continuous_subtypeVal.comp a.continuous)
    (thin_partition_control_of_narrow_boundaries L B O bo a bm mid (construct L a lb bm mid))

theorem identity_isotopy_neighborhood_of_narrow_boundaries [CompactSpace S] [ChartedSpace Plane S]
    {P : Set S} {ι : Type} [Finite ι]
    (D : ι → IsotopyCell S)
    (cover : ∀ x : S, ∃ i, x ∈ (D i).A)
    (overlap : ∀ i j, i ≠ j → (D i).A ∩ (D j).A ⊆ frontier (D i).A ∩ frontier (D j).A)
    (cellmark : ∀ i (z : (D i).A), z.val ∈ P →
      z.val ∈ frontier (D i).A ∨ (D i).e.symm z = diskCenter)
    (fin : P.Finite)
    (K : IncidentSkeleton (⋃ i, frontier (D i).A))
    (markV : P ∩ (⋃ i, frontier (D i).A) ⊆ K.V)
    (strip : K.HasEdgeStrips)
    (construct : ∀ (L B O : IsotopyCell S) (a : Circle × I ≃ₜ ↥(O.A \ interior L.A)),
      L.A ⊆ interior B.A → B.A ⊆ interior O.A →
      (∀ z s, (a (z,s)).val ∈ B.A ↔ s ≤ collarMid) →
      frontier B.A = annulusLevel a collarMid →
      NarrowBoundaryPartitions L B O a) :
    Surface.Isotopy.IdentityIsotopyNeighborhood S P := by
  apply identity_isotopy_neighborhood_of_single_disk_control D cover overlap cellmark fin K markV strip
  intro O B bo cen marks
  exact smallCorrection_of_narrow_boundaries B O bo (interior_subset cen) marks
    (fun L a lb => construct L B O a lb bo)

end Surface.Disk
end
