/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinDiskGlue

/-! # A circle and an attaching arc in a Hausdorff space -/
@[expose] public section
open Surface.Annulus Surface.Disk
open Set Function Surface Thurston Thurston.Sphere Topology Metric
open scoped OnePoint unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] {D : Set S} {x y : S}

/-- Transport the two complementary parametrized arcs of a round circle. -/
theorem split_circle (hd : Nonempty (D ≃ₜ Circle)) (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    ∃ u v : Path x y, Injective u ∧ Injective v ∧ range u ∪ range v = D ∧
      range u ∩ range v = {x,y} := by
  let R : Set Y := OnePoint.some '' sphere (0:ℂ) 1
  let k : Circle ≃ₜ R := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _
  let e := hd.some.trans k
  let p := e ⟨x,hx⟩
  let q := e ⟨y,hy⟩
  have pq : p.val ≠ q.val := fun h => ne (congrArg Subtype.val (e.injective (Subtype.ext h)))
  obtain ⟨u,v,iu,iv,whole,meet⟩ := jordan_paths ⟨k.symm⟩ p.property q.property pq
  let j : R → S := Subtype.val ∘ e.symm
  have cj : Continuous j := continuous_subtypeVal.comp e.symm.continuous
  have ij : Injective j := Subtype.val_injective.comp e.symm.injective
  have jp : j p = x := congrArg Subtype.val (e.symm_apply_apply _)
  have jq : j q = y := congrArg Subtype.val (e.symm_apply_apply _)
  have tr (a : Path p.val q.val) (ia : Injective a) (sub : range a ⊆ R) :
      ∃ b : Path x y, Injective b ∧ range b = j '' (Subtype.val ⁻¹' range a) := by
    let r : I → R := fun t => ⟨a t,sub (mem_range_self t)⟩
    have cr : Continuous r := a.continuous.subtype_mk _
    have ir : Injective r := fun _ _ h => ia (congrArg Subtype.val h)
    let b : Path x y := ⟨⟨j ∘ r,cj.comp cr⟩,(congrArg j (Subtype.ext a.source : r 0 = p)).trans jp,
      (congrArg j (Subtype.ext a.target : r 1 = q)).trans jq⟩
    refine ⟨b,ij.comp ir,?_⟩
    change range (j ∘ r) = _
    rw [range_comp]
    congr 1
    ext z
    exact ⟨by rintro ⟨t,rfl⟩; exact mem_range_self _,by
      rintro ⟨t,h⟩; exact ⟨t,Subtype.ext h⟩⟩
  obtain ⟨a,ia,ra⟩ := tr u iu (subset_union_left.trans whole.subset)
  obtain ⟨b,ib,rb⟩ := tr v iv (subset_union_right.trans whole.subset)
  refine ⟨a,b,ia,ib,?_,?_⟩
  · rw [ra,rb,← image_union,← preimage_union,whole]
    ext z
    exact ⟨by rintro ⟨t,_,rfl⟩; exact (e.symm t).property,
      fun h => ⟨e ⟨z,h⟩,(e _).property,congrArg Subtype.val (e.symm_apply_apply _)⟩⟩
  · have pp : Subtype.val ⁻¹' ({p.val,q.val} : Set Y) = ({p,q} : Set R) := by
      ext z
      simp only [mem_preimage,mem_insert_iff,mem_singleton_iff,Subtype.val_inj]
    rw [ra,rb,← image_inter ij,← preimage_inter,meet,pp,image_pair,jp,jq]

variable [T2Space S]

theorem replace_arc {u v : Path x y} (iv : Injective v) (hd : Nonempty (D ≃ₜ Circle))
    (cov : range u ∪ range v = D) (meet : range u ∩ range v = {x,y})
    (a : Path x y) (ia : Injective a) (ends : range a ∩ D = {x,y}) :
    Nonempty (↥(range u ∪ range a) ≃ₜ Circle) := by
  let V := (v.continuous.isClosedEmbedding iv).isEmbedding.toHomeomorph
  let A := (a.continuous.isClosedEmbedding ia).isEmbedding.toHomeomorph
  let h := V.symm.trans A
  have ag (r : range u) (s : range v) : ((Homeomorph.refl (range u)) r).val = (h s).val ↔
      r.val = s.val := by
    obtain ⟨t,rfl⟩ := V.surjective s
    rw [show h (V t) = A t by rw [Homeomorph.trans_apply,V.symm_apply_apply]]
    change r.val = a t ↔ r.val = v t
    constructor
    · intro k
      have m := cov.subset (Or.inl r.property)
      rcases ends.subset ⟨⟨t,k.symm⟩,m⟩ with l|l
      · rw [ia (k.symm.trans (l.trans a.source.symm)),v.source]; exact l
      · rw [ia (k.symm.trans (l.trans a.target.symm)),v.target]; exact l
    · intro k
      rcases meet.subset ⟨r.property,⟨t,k.symm⟩⟩ with l|l
      · rw [iv (k.symm.trans (l.trans v.source.symm)),a.source]; exact l
      · rw [iv (k.symm.trans (l.trans v.target.symm)),a.target]; exact l
  obtain ⟨g,_⟩ := glue_compact_homeos (isCompact_range u.continuous)
    (isCompact_range v.continuous) (Homeomorph.refl _) h ag
  exact ⟨g.symm.trans ((Homeomorph.setCongr cov).trans hd.some)⟩

/-- Attaching an embedded arc to a circle gives two new circles,
one for each complementary boundary arc. -/
theorem cut_pair {α : I → S} (hd : Nonempty (D ≃ₜ Circle))
    (ca : Continuous α) (ia : Injective α) (a0 : α 0 ∈ D) (a1 : α 1 ∈ D)
    (inside : ∀ t ∈ Ioo (0:I) 1, α t ∉ D) :
    ∃ C E : Set S, Nonempty (C ≃ₜ Circle) ∧ Nonempty (E ≃ₜ Circle) ∧
      C ∩ E = range α ∧ C ∪ E = D ∪ range α ∧ C ≠ E := by
  let a : Path (α 0) (α 1) := ⟨⟨α,ca⟩,rfl,rfl⟩
  have ends : range α ∩ D = {α 0,α 1} := by
    refine Subset.antisymm ?_ (pair_subset_iff.mpr ⟨⟨mem_range_self _,a0⟩,⟨mem_range_self _,a1⟩⟩)
    rintro _ ⟨⟨t,rfl⟩,m⟩
    rcases (show (0:I) ≤ t from bot_le).eq_or_lt with h|h
    · exact Or.inl (congrArg α h.symm)
    rcases (show t ≤ (1:I) from le_top).eq_or_lt with k|k
    · exact Or.inr (congrArg α k)
    exact (inside t ⟨h,k⟩ m).elim
  obtain ⟨u,v,iu,iv,cov,meet⟩ := split_circle hd a0 a1 (ia.ne zero_ne_one)
  refine ⟨range u ∪ range α,range v ∪ range α,replace_arc iv hd cov meet a ia ends,
    replace_arc iu hd ((union_comm _ _).trans cov) ((inter_comm _ _).trans meet) a ia ends,?_,?_,?_⟩
  · rw [← inter_union_distrib_right,meet,← ends,union_eq_self_of_subset_left inter_subset_left]
  · rw [← cov]
    ext z
    simp only [mem_union]
    tauto
  · intro eq
    obtain ⟨t,lo,hi⟩ := exists_between (show (0:I) < 1 from zero_lt_one)
    have z := eq.subset (Or.inl (mem_range_self (f:=u) t))
    have hit : u t ∈ ({α 0,α 1} : Set S) := z.elim
      (fun h => meet.subset ⟨mem_range_self _,h⟩)
      (fun h => ends.subset ⟨h,cov.subset (Or.inl (mem_range_self _))⟩)
    rcases hit with l|r
    · exact lo.ne' (iu (l.trans u.source.symm))
    · exact hi.ne (iu (r.trans u.target.symm))

end Surface.Epstein
end
