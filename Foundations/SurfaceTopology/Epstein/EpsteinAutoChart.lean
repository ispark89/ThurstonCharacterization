/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinAutoSide

/-! # Straightening a circle toward a prescribed side -/
@[expose] public section
open Set Function Topology Surface Thurston Filter
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] {C A B : Set S}


variable {U : Set S} [T2Space S] [ChartedSpace Plane S]

theorem side_chart (hc : Jordan C) (o : IsOpen U) (s : C ⊆ U)
    (a : IsOpen A) (b : IsOpen B) (d : Disjoint A B)
    (p : A ∪ B = U \ C) (fa : C ⊆ frontier A) (fb : C ⊆ frontier B) (x : C) :
    ∃ c : OpenPartialHomeomorph S (ℝ × ℝ), x.val ∈ c.source ∧ c x.val = 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), (c.symm z ∈ C ↔ z.1 = 0) ∧ (c.symm z ∈ A ↔ 0 < z.1) := by
  obtain ⟨c,src,zero,near⟩ := local_jordan_chart hc x.property
  change c x.val = 0 at zero
  have t : (0 : ℝ × ℝ) ∈ c.target := zero ▸ c.map_source src
  have cx : c.symm 0 = x.val := by rw [← zero,c.left_inv src]
  have n := Filter.inter_mem (c.open_target.mem_nhds t)
    ((c.continuousAt_symm t).preimage_mem_nhds (t := U ∩ {y | y ∈ C ↔ (c y).1 = 0})
      (by rw [cx]; exact Filter.inter_mem (o.mem_nhds (s x.property)) near))
  rw [nhds_prod_eq] at n
  obtain ⟨L,hl,T,ht,m⟩ := Filter.mem_prod_iff.mp n
  obtain ⟨l,r,⟨ln,rp⟩,lr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hl
  obtain ⟨u,v,⟨un,vp⟩,uv⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  let W := Ioo l r ×ˢ Ioo u v
  let E := Ioo l 0 ×ˢ Ioo u v
  let F := Ioo 0 r ×ˢ Ioo u v
  have all : W ⊆ c.target ∩ c.symm ⁻¹' (U ∩ {y | y ∈ C ↔ (c y).1 = 0}) :=
    fun _ h => m ⟨lr h.1,uv h.2⟩
  have wt : W ⊆ c.target := all.trans inter_subset_left
  have ew : E ⊆ W := prod_mono (Ioo_subset_Ioo le_rfl rp.le) Subset.rfl
  have fw : F ⊆ W := prod_mono (Ioo_subset_Ioo ln.le le_rfl) Subset.rfl
  have mem {z} (h : z ∈ W) : c.symm z ∈ C ↔ z.1 = 0 := by
    have e : c.symm z ∈ C ↔ (c (c.symm z)).1 = 0 := (all h).2.2
    rwa [c.right_inv (wt h)] at e
  have eq : (c.symm '' E) ∪ (c.symm '' F) = c.symm '' W \ C := by
    ext y
    constructor
    · rintro (⟨z,h,rfl⟩|⟨z,h,rfl⟩)
      · exact ⟨mem_image_of_mem _ (ew h),fun k => h.1.2.ne ((mem (ew h)).mp k)⟩
      · exact ⟨mem_image_of_mem _ (fw h),fun k => h.1.1.ne' ((mem (fw h)).mp k)⟩
    · rintro ⟨⟨z,h,rfl⟩,k⟩
      rcases lt_or_gt_of_ne (mt (mem h).mpr k) with l'|g
      · exact Or.inl ⟨z,⟨⟨h.1.1,l'⟩,h.2⟩,rfl⟩
      · exact Or.inr ⟨z,⟨⟨g,h.1.2⟩,h.2⟩,rfl⟩
  have sub : c.symm '' E ∪ c.symm '' F ⊆ A ∪ B := by
    rw [eq,p]
    exact fun _ h => ⟨(show c.symm '' W ⊆ U from image_subset_iff.mpr
      (fun _ i => (all i).2.1)) h.1,h.2⟩
  have coE := (isPreconnected_Ioo.prod isPreconnected_Ioo).image c.symm
    (c.continuousOn_symm.mono (ew.trans wt))
  have coF := (isPreconnected_Ioo.prod isPreconnected_Ioo).image c.symm
    (c.continuousOn_symm.mono (fw.trans wt))
  have w : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have zw : (0:ℝ × ℝ) ∈ W := ⟨⟨ln,rp⟩,un,vp⟩
  have hit {Y Z : Set S} (oy : IsOpen Y) (oz : IsOpen Z) (dy : Disjoint Y Z)
      (fy : C ⊆ frontier Y) (sub' : c.symm '' E ∪ c.symm '' F ⊆ Y ∪ Z)
      (off : Y ⊆ Cᶜ) : c.symm '' E ⊆ Y ∨ c.symm '' F ⊆ Y := by
    obtain ⟨y,wy,yy⟩ := mem_closure_iff.mp (frontier_subset_closure (fy x.property)) _
      (c.symm.isOpen_image_of_subset_source w wt) ⟨0,zw,cx⟩
    rcases eq.symm.subset ⟨wy,off yy⟩ with e|f
    · exact Or.inl (coE.subset_left_of_subset_union oy oz dy
        (subset_union_left.trans sub') ⟨y,e,yy⟩)
    exact Or.inr (coF.subset_left_of_subset_union oy oz dy
      (subset_union_right.trans sub') ⟨y,f,yy⟩)
  have aoff : A ⊆ Cᶜ := fun _ h => (p.subset (.inl h)).2
  have boff : B ⊆ Cᶜ := fun _ h => (p.subset (.inr h)).2
  have sep : (c.symm '' E ⊆ A ∧ c.symm '' F ⊆ B) ∨
      (c.symm '' E ⊆ B ∧ c.symm '' F ⊆ A) := by
    rcases hit a b d fa sub aoff with g|g <;>
      rcases hit b a d.symm fb (sub.trans (union_comm _ _).subset) boff with h|h
    · obtain ⟨q,hq⟩ := nonempty_Ioo.mpr ln
      have z : (q,0) ∈ E := ⟨hq,un,vp⟩
      exact (disjoint_left.mp d (g (mem_image_of_mem _ z)) (h (mem_image_of_mem _ z))).elim
    · exact Or.inl ⟨g,h⟩
    · exact Or.inr ⟨h,g⟩
    · obtain ⟨q,hq⟩ := nonempty_Ioo.mpr rp
      have z : (q,0) ∈ F := ⟨hq,un,vp⟩
      exact (disjoint_left.mp d (g (mem_image_of_mem _ z)) (h (mem_image_of_mem _ z))).elim
  have hitA {z} (h : z ∈ W) (g : c.symm z ∈ A) : z.1 < 0 ∨ 0 < z.1 :=
    lt_or_gt_of_ne (mt (mem h).mpr (aoff g))
  rcases sep with ⟨e,f⟩|⟨e,f⟩
  · let c' := c.transHomeomorph (Homeomorph.neg (ℝ × ℝ))
    refine ⟨c',src,show -(c x.val) = 0 by rw [zero,neg_zero],?_⟩
    have n' : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), -z ∈ W :=
      continuous_neg.continuousAt.preimage_mem_nhds (by rw [neg_zero]; exact w.mem_nhds zw)
    filter_upwards [n'] with z hz
    change (c.symm (-z) ∈ C ↔ z.1 = 0) ∧ (c.symm (-z) ∈ A ↔ 0 < z.1)
    rw [mem hz,Prod.fst_neg,neg_eq_zero]
    refine ⟨Iff.rfl,?_,?_⟩
    · intro h
      have g := (hitA hz h).resolve_right (fun i => disjoint_left.mp d h
        (f ⟨-z,⟨⟨i,hz.1.2⟩,hz.2⟩,rfl⟩))
      exact neg_neg_iff_pos.mp g
    · exact fun g => e ⟨-z,⟨⟨hz.1.1,neg_neg_of_pos g⟩,hz.2⟩,rfl⟩
  refine ⟨c,src,zero,?_⟩
  filter_upwards [w.mem_nhds zw] with z hz
  refine ⟨mem hz,fun h => (hitA hz h).resolve_left ?_,fun g =>
    f ⟨z,⟨⟨g,hz.1.2⟩,hz.2⟩,rfl⟩⟩
  exact fun i => disjoint_left.mp d h (e ⟨z,⟨⟨hz.1.1,i⟩,hz.2⟩,rfl⟩)

end Surface.Epstein
end

