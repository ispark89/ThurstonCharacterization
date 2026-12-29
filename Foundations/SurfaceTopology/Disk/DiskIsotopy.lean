/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.RelativeDiskIsotopy
public import Foundations.SurfaceTopology.Separation.SideIntersection

@[expose] public section
open HyperbolicSurface.Representatives Surface.Isotopy Surface.Separation Surface.Curves
/-! # Disk homeomorphisms and isotopies in arbitrary ambient spaces -/
open Set Function Surface Thurston Thurston.Sphere Topology Complex
open scoped unitInterval OnePoint
noncomputable section
namespace Surface.Disk
open Pants

/-- Radial extension of an arbitrary circle homeomorphism to the closed
unit disk with the prescribed boundary values. -/
theorem radial_disk_extension (e : Circle ≃ₜ Circle) :
    ∃ E : UnitDisk ≃ₜ UnitDisk, ∀ z : Circle,
      (E ⟨z,Metric.sphere_subset_closedBall z.property⟩).val = (e z).val := by
  let F (z : I × Circle) : UnitDisk := ⟨z.1.val • (z.2:ℂ), by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg z.1.property.1,
      Circle.norm_coe,mul_one]
    exact z.1.property.2⟩
  have cn : Continuous F := Continuous.subtype_mk
    ((continuous_subtypeVal.comp continuous_fst).smul (continuous_subtypeVal.comp continuous_snd)) _
  have nf (z : I × Circle) : ‖(F z).val‖ = z.1.val := by
    change ‖z.1.val • (z.2:ℂ)‖ = _
    rw [norm_smul,Real.norm_of_nonneg z.1.property.1,Circle.norm_coe,mul_one]
  have sur : Surjective F := by
    intro z
    by_cases h : z.val = 0
    · exact ⟨(0,1),Subtype.ext (by simp [F,h])⟩
    have pos := norm_pos_iff.mpr h
    let w : Circle := ⟨‖z.val‖⁻¹ • z.val,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne'])⟩
    let t : I := ⟨‖z.val‖,pos.le,by have hz : z.val ∈ Metric.closedBall (0:ℂ) 1 := z.property; exact (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)⟩
    exact ⟨(t,w),Subtype.ext (by
      change ‖z.val‖ • (‖z.val‖⁻¹ • z.val) = z.val
      rw [smul_inv_smul₀ pos.ne'])⟩
  let g (z : I × Circle) := (z.1,e z.2)
  have cg : Continuous g := continuous_fst.prodMk (e.continuous.comp continuous_snd)
  have match' (x y : I × Circle) : F x = F y ↔ F (g x) = F (g y) := by
    have aux (a b : Circle) {t : I} (ht : t.val ≠ 0) :
        F (t,a) = F (t,b) ↔ a = b := by
      constructor
      · intro h
        apply Subtype.ext
        have h' := congrArg (fun z : UnitDisk => t.val⁻¹ • z.val) h
        simpa only [F,inv_smul_smul₀ ht] using h'
      · intro h; rw [h]
    have xyg : x.1 = y.1 → (F x = F y ↔ F (g x) = F (g y)) := by
      obtain ⟨t,a⟩ := x
      obtain ⟨s,b⟩ := y
      dsimp
      rintro rfl
      by_cases z : t.val = 0
      · simp [F,g,z]
      · rw [aux a b z,show F (g (t,a)) = F (g (t,b)) ↔ e a = e b from aux (e a) (e b) z]
        exact e.injective.eq_iff.symm
    constructor
    · intro h
      exact (xyg (Subtype.ext ((nf x).symm.trans ((congrArg (fun z : UnitDisk => ‖z.val‖) h).trans (nf y))))).mp h
    · intro h
      have ht : x.1 = y.1 := Subtype.ext
        ((nf (g x)).symm.trans ((congrArg (fun z : UnitDisk => ‖z.val‖) h).trans (nf (g y))))
      exact (xyg ht).mpr h
  obtain ⟨s,hs⟩ := sur.hasRightInverse
  let H := F ∘ g ∘ s
  have comp (x) : H (F x) = F (g x) := (match' _ _).mp (hs (F x))
  have ch : Continuous H := (cn.isClosedMap.isQuotientMap cn sur).continuous_iff.mpr
    ((show H ∘ F = F ∘ g from funext comp).symm ▸ cn.comp cg)
  have hi : Injective H := fun x y h => ((hs x).symm.trans ((match' _ _).mpr h)).trans (hs y)
  have hsur : Surjective H := by
    intro y
    obtain ⟨⟨t,z⟩,rfl⟩ := sur y
    exact ⟨F (t,e.symm z),by rw [comp]; simp [g]⟩
  let E := Equiv.ofBijective H ⟨hi,hsur⟩
  have cE : Continuous E := ch
  let G := cE.homeoOfEquivCompactToT2
  refine ⟨G,?_⟩
  intro z
  change (H ⟨z,Metric.sphere_subset_closedBall z.property⟩).val = _
  have hf : F (1,z) = ⟨z,Metric.sphere_subset_closedBall z.property⟩ := Subtype.ext (by simp [F])
  rw [← hf,comp]
  simp [F,g]

/-- Pasting two compact-domain homeomorphisms on exactly matching
overlaps. The target pieces need only be subsets of a Hausdorff space. -/
theorem glue_compact_homeos {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    [T2Space S] [T2Space T] {A B : Set S} {C D : Set T}
    (ca : IsCompact A) (cb : IsCompact B) (e : A ≃ₜ C) (f : B ≃ₜ D)
    (agree : ∀ x : A, ∀ y : B, (e x).val = (f y).val ↔ x.val = y.val) :
    ∃ g : ↥(A ∪ B) ≃ₜ ↥(C ∪ D),
      (∀ x : A, (g ⟨x.val,Or.inl x.property⟩).val = (e x).val) ∧
      ∀ y : B, (g ⟨y.val,Or.inr y.property⟩).val = (f y).val := by
  classical
  let E (z : ↥(A ∪ B)) : ↥(C ∪ D) := if hz : z.val ∈ A then
    ⟨(e ⟨z.val,hz⟩).val,Or.inl (e _).property⟩
    else ⟨(f ⟨z.val,z.property.resolve_left hz⟩).val,Or.inr (f _).property⟩
  have l (z : ↥(A ∪ B)) (hz : z.val ∈ A) : (E z).val = (e ⟨z.val,hz⟩).val := by
    simp [E,hz]
  have r (z : ↥(A ∪ B)) (hz : z.val ∈ B) : (E z).val = (f ⟨z.val,hz⟩).val := by
    by_cases h : z.val ∈ A
    · rw [l z h]
      exact (agree _ _).mpr rfl
    · simp [E,h]
  let L := (Subtype.val : ↥(A ∪ B) → S) ⁻¹' A
  let R := (Subtype.val : ↥(A ∪ B) → S) ⁻¹' B
  have lc : IsClosed L := ca.isClosed.preimage continuous_subtypeVal
  have rc : IsClosed R := cb.isClosed.preimage continuous_subtypeVal
  have all : L ∪ R = univ := eq_univ_of_forall fun z => z.property
  have cl : ContinuousOn (fun z => (E z).val) L := by
    rw [continuousOn_iff_continuous_domRestrict]
    let h : L → A := fun z => ⟨z.val.val,z.property⟩
    have ch : Continuous h := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact (continuous_subtypeVal.comp (e.continuous.comp ch)).congr (fun z => (l z.val z.property).symm)
  have cr : ContinuousOn (fun z => (E z).val) R := by
    rw [continuousOn_iff_continuous_domRestrict]
    let h : R → B := fun z => ⟨z.val.val,z.property⟩
    have ch : Continuous h := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact (continuous_subtypeVal.comp (f.continuous.comp ch)).congr (fun z => (r z.val z.property).symm)
  have ce : Continuous E := (continuousOn_univ.mp (all ▸ cl.union_of_isClosed cr lc rc)).subtype_mk _
  have inj : Injective E := by
    intro x y eq
    have h := congrArg Subtype.val eq
    rcases x.property with xa|xb <;> rcases y.property with ya|yb
    · rw [l x xa,l y ya] at h
      exact Subtype.ext (congrArg (fun z : A => z.val) (e.injective (Subtype.ext h)))
    · rw [l x xa,r y yb] at h
      exact Subtype.ext ((agree _ _).mp h)
    · rw [r x xb,l y ya] at h
      exact Subtype.ext (((agree _ _).mp h.symm).symm)
    · rw [r x xb,r y yb] at h
      exact Subtype.ext (congrArg (fun z : B => z.val) (f.injective (Subtype.ext h)))
  have sur : Surjective E := by
    intro z
    rcases z.property with zc|zd
    · obtain ⟨x,h⟩ := e.surjective ⟨z.val,zc⟩
      exact ⟨⟨x.val,Or.inl x.property⟩,Subtype.ext
        ((l _ x.property).trans (congrArg Subtype.val h))⟩
    · obtain ⟨x,h⟩ := f.surjective ⟨z.val,zd⟩
      exact ⟨⟨x.val,Or.inr x.property⟩,Subtype.ext
        ((r _ x.property).trans (congrArg Subtype.val h))⟩
  let := isCompact_iff_compactSpace.mp (ca.union cb)
  let h := Equiv.ofBijective E ⟨inj,sur⟩
  have ch : Continuous h := ce
  exact ⟨ch.homeoOfEquivCompactToT2,fun x => l _ _,fun y => r _ _⟩

/-- A closed Jordan side has a disk parametrization whose boundary is
exactly the prescribed Jordan curve. -/
theorem closed_jordan_disk {C : Set Y} {p : Y}
    (hc : Nonempty (C ≃ₜ Circle)) (hp : p ∉ C) :
    ∃ e : UnitDisk ≃ₜ ↥(closure (side C p)),
      ∀ z : UnitDisk, (e z).val ∈ C ↔ ‖z.val‖ = 1 := by
  obtain ⟨j,cj,oj,ij,ball,edge⟩ := side_disk_chart hc hp
  have range' : j '' UnitDisk = closure (side C p) := by
    rw [← ball]
    apply Subset.antisymm ?_ (closure_minimal (image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall _ _).image cj).isClosed)
    rw [← closure_ball (0:ℂ) one_ne_zero]
    exact image_closure_subset_closure_image cj
  let h : UnitDisk → Y := fun z => j z
  have hh : Continuous h := cj.comp continuous_subtypeVal
  have ih : Injective h := ij.comp Subtype.val_injective
  have rh : range h = closure (side C p) := by
    rw [← range']
    ext z; constructor
    · rintro ⟨w,rfl⟩; exact ⟨w,w.property,rfl⟩
    · rintro ⟨w,hw,rfl⟩; exact ⟨⟨w,hw⟩,rfl⟩
  let e := (hh.isClosedEmbedding ih).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rh)
  refine ⟨e,fun z => ?_⟩
  change j z.val ∈ C ↔ _
  rw [← edge,ij.mem_set_image,mem_sphere_zero_iff_norm]

/-- Any prescribed homeomorphism of two Jordan boundaries extends to
their closed disks. The interior regions may be chosen independently. -/
theorem jordan_disk_extension {U V : Set Y} (uo : IsOpen U) (uc : IsConnected U)
    (vo : IsOpen V) (vc : IsConnected V)
    (cu : Nonempty (↥(frontier U) ≃ₜ Circle))
    (cv : Nonempty (↥(frontier V) ≃ₜ Circle))
    (b : ↥(frontier U) ≃ₜ ↥(frontier V)) :
    ∃ H : ↥(closure U) ≃ₜ ↥(closure V),
      ∀ x : frontier U, (H ⟨x.val,x.property.1⟩).val = (b x).val := by
  have disk {W : Set Y} (op : IsOpen W) (con : IsConnected W)
      (hc : Nonempty (↥(frontier W) ≃ₜ Circle)) :
      ∃ e : UnitDisk ≃ₜ ↥(closure W),
        ∀ z : UnitDisk, (e z).val ∈ frontier W ↔ ‖z.val‖ = 1 := by
    obtain ⟨p,hp⟩ := con.nonempty
    have away : W ⊆ (frontier W)ᶜ := fun _ h b => b.2 (op.interior_eq.symm ▸ h)
    have eq : side (frontier W) p = W := by
      refine Subset.antisymm ?_ (con.isPreconnected.subset_connectedComponentIn hp away)
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset op
        ⟨p,mem_connectedComponentIn (away hp),hp⟩ ?_
      rintro z ⟨cl,zs⟩
      by_contra outside
      exact side_sub _ _ zs ⟨cl,fun h => outside (interior_subset h)⟩
    obtain ⟨e,h⟩ := closed_jordan_disk hc (away hp)
    exact ⟨e.trans (Homeomorph.setCongr (congrArg closure eq)),h⟩
  obtain ⟨a,ha⟩ := disk uo uc cu
  obtain ⟨c,hc⟩ := disk vo vc cv
  have boundary {W : Set Y} (e : UnitDisk ≃ₜ ↥(closure W))
      (h : ∀ z : UnitDisk, (e z).val ∈ frontier W ↔ ‖z.val‖ = 1) :
      ∃ f : Circle ≃ₜ ↥(frontier W),
        ∀ z : Circle, (f z).val = (e ⟨z,Metric.sphere_subset_closedBall z.property⟩).val := by
    let j : Circle → frontier W := fun z =>
      ⟨(e ⟨z,Metric.sphere_subset_closedBall z.property⟩).val,
        (h _).mpr (Circle.norm_coe z)⟩
    have cj : Continuous j := (continuous_subtypeVal.comp (e.continuous.comp
      (continuous_subtypeVal.subtype_mk _))).subtype_mk _
    have ij : Injective j := fun x y h' => Subtype.ext (congrArg (fun z : UnitDisk => z.val) <|
      e.injective (Subtype.ext (congrArg (fun z : frontier W => z.val) h')))
    have sj : Surjective j := by
      intro x
      obtain ⟨z,hz⟩ := e.surjective ⟨x,x.property.1⟩
      have mem : (e z).val ∈ frontier W := by rw [hz]; exact x.property
      let w : Circle := ⟨z.val,mem_sphere_zero_iff_norm.mpr ((h z).mp mem)⟩
      exact ⟨w,Subtype.ext (congrArg (fun z : closure W => z.val) hz)⟩
    let f := Equiv.ofBijective j ⟨ij,sj⟩
    have cf : Continuous f := cj
    exact ⟨cf.homeoOfEquivCompactToT2,fun _ => rfl⟩
  obtain ⟨a₀,ea⟩ := boundary a ha
  obtain ⟨c₀,ec⟩ := boundary c hc
  let k := (a₀.trans b).trans c₀.symm
  obtain ⟨K,hK⟩ := radial_disk_extension k
  refine ⟨(a.symm.trans K).trans c,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := a₀.surjective x
  have hz : a ⟨z,Metric.sphere_subset_closedBall z.property⟩ =
      (⟨(a₀ z).val,(a₀ z).property.1⟩ : closure U) := Subtype.ext (ea z).symm
  change (c (K (a.symm ⟨(a₀ z).val,(a₀ z).property.1⟩))).val = _
  rw [← hz,a.symm_apply_apply]
  have eK : K ⟨z,Metric.sphere_subset_closedBall z.property⟩ =
      ⟨(k z).val,Metric.sphere_subset_closedBall (k z).property⟩ := Subtype.ext (hK z)
  rw [eK,← ec (k z)]
  exact congrArg Subtype.val (c₀.apply_symm_apply (b (a₀ z)))


end Surface.Disk
end
