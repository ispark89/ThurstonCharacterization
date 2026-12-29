/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinChart
public import Foundations.SurfaceTopology.Epstein.EpsteinUncap

/-!
# Charts on a capped surface

The exterior collar of each rim becomes a disk after the rim is
contracted. Away from the two centers the quotient map is an open
embedding. Both constructions work without choosing a covering space.
-/

@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
namespace Cut
variable {S : Type} [TopologicalSpace S] (D : Cut S)

theorem cap_fiber (i : Bool) {x : D.extSet} :
    D.caps.q x = D.cap i ↔ ∃ z, D.edge i z = x := by
  refine ⟨fun h => ?_, by rintro ⟨z,rfl⟩; exact D.cap_eq i z⟩
  rcases (D.caps.eq x (D.edge i 1)).mp h with e|l|r
  · exact ⟨1,e.symm⟩
  · cases i
    · exact l.1
    · exact (disjoint_left.mp D.caps.dis l.2 (mem_range_self _)).elim
  · cases i
    · exact (disjoint_left.mp D.caps.dis (mem_range_self _) r.2).elim
    · exact r.1

/-- Away from both rims, the quotient is injective and open. -/
theorem exterior_embedding [T2Space S] :
    IsOpenEmbedding (fun x : ↥((range D.b)ᶜ) =>
      D.caps.q ⟨x.val,Or.inl (Or.inl x.property)⟩) := by
  let j (x : ↥((range D.b)ᶜ)) : D.extSet := ⟨x.val,Or.inl (Or.inl x.property)⟩
  have cj : Continuous j := continuous_subtypeVal.subtype_mk _
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_quotient_mk'.comp cj)
  · intro x y e
    exact Subtype.ext (congrArg (Subtype.val : D.extSet → S) (D.unique_off (y:=j x) (x:=j y) e y.property))
  · intro U op
    apply (isQuotientMap_quotient_mk' (s:=D.caps.rel)).isCoinducing.isOpen_preimage.mp
    have eq : D.caps.q ⁻¹' ((D.caps.q ∘ j) '' U) =
        (Subtype.val : D.extSet → S) ⁻¹' (Subtype.val '' U) := by
      ext x
      constructor
      · rintro ⟨y,hy,e⟩
        have a : x = j y := D.unique_off e.symm y.property
        exact ⟨y,hy,congrArg Subtype.val a.symm⟩
      · rintro ⟨y,hy,e⟩
        exact ⟨y,hy,congrArg D.caps.q (show j y = x from Subtype.ext e)⟩
    change IsOpen (D.caps.q ⁻¹' ((D.caps.q ∘ j) '' U))
    rw [eq]
    exact (((isCompact_range D.b.continuous).isClosed.isOpen_compl).isOpenMap_subtypeVal U op).preimage
      continuous_subtypeVal

private def center : UnitDisk := ⟨0,mem_closedBall_self zero_le_one⟩

private theorem polar_surj : Surjective (fun a : Circle × I => polar center a.1 a.2) := by
  intro x
  by_cases h : x.val = 0
  · exact ⟨(1,0),(polar_zero center 1).trans (Subtype.ext h.symm)⟩
  have pos := norm_pos_iff.mpr h
  let z : Circle := ⟨‖x.val‖⁻¹ • x.val,by
    change _ ∈ sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le)]
    exact inv_mul_cancel₀ pos.ne'⟩
  let t : I := ⟨‖x.val‖,pos.le,by simpa only [mem_closedBall,dist_zero_right] using x.property⟩
  refine ⟨(z,t),Subtype.ext ?_⟩
  change (1-‖x.val‖) • (0:ℂ) + ‖x.val‖ • (‖x.val‖⁻¹ • x.val) = x.val
  rw [smul_zero,zero_add,smul_inv_smul₀ pos.ne']

variable [T2Space S] [ChartedSpace Plane S]

/-- The cone on the outer rim is an embedded closed disk whose image
contains a neighborhood of the contracted rim. -/
theorem cap_disk (i : Bool) :
    ∃ u : C(UnitDisk,D.caps.Space), Injective u ∧
      u ⟨0,mem_closedBall_self zero_le_one⟩ = D.cap i ∧ D.cap i ∈ interior (range u) := by
  obtain ⟨E,same,_,meet,near⟩ := D.exterior_band isClosed_empty (disjoint_empty _) i
  have rim (z : Circle) : ∃ t, (D.edge i t).val = E.b (z,0) := by
    change E.b (z,0) ∈ D.level (if i then 1 else 0)
    rw [← same]; exact ⟨z,rfl⟩
  have onRim (a : Circle × I) (h : E.b a ∈ range D.b) : a.2 = 0 := by
    obtain ⟨z,e⟩ := meet ⟨mem_range_self a,h⟩
    exact congrArg Prod.snd (E.inj e.symm)
  have ext (a : Circle × I) : E.b a ∈ D.extSet := by
    by_cases h : E.b a ∈ range D.b
    · obtain ⟨z,e⟩ := meet ⟨mem_range_self a,h⟩
      obtain ⟨t,ht⟩ := rim z
      change E.b (z,0) = E.b a at e
      rw [← e,← ht]
      exact (D.edge i t).property
    · exact Or.inl (Or.inl h)
  let a (v : Circle × I) : D.extSet := ⟨E.b v,ext v⟩
  let k : C(Circle × I,D.caps.Space) :=
    ⟨D.caps.q ∘ a,continuous_quotient_mk'.comp (E.b.continuous.subtype_mk _)⟩
  have k0 (z : Circle) : k (z,0) = D.cap i := (D.cap_fiber i).mpr
    ⟨_,Subtype.ext (rim z).choose_spec⟩
  let π : C(Circle × I,UnitDisk) := ⟨fun v => polar center v.1 v.2,polar_cont _⟩
  have qm : IsQuotientMap π := π.continuous.isClosedMap.isQuotientMap π.continuous polar_surj
  have fac : FactorsThrough k π := by
    rintro ⟨x,r⟩ ⟨y,s⟩ e
    obtain ⟨rfl,inj⟩ := polar_inj (p:=center)
      (show ‖(0:ℂ)‖ < 1 by simp) x y r s e
    rcases r.property.1.eq_or_lt with h|h
    · rw [show r = 0 from Subtype.ext h.symm,k0,k0]
    · rw [inj h]
  let u := qm.lift k fac
  have eq (v) : u (π v) = k v := congrArg (fun f => f v) (qm.lift_comp k fac)
  have uc : u center = D.cap i := by
    rw [← polar_zero center 1]
    exact (eq (1,0)).trans (k0 1)
  refine ⟨u,?_,uc,?_⟩
  · intro x y
    obtain ⟨v,rfl⟩ := qm.surjective x
    obtain ⟨w,rfl⟩ := qm.surjective y
    rw [eq,eq]
    intro h
    by_cases hv : E.b v ∈ range D.b
    · have hw : E.b w ∈ range D.b := by
        by_contra no
        have e : a v = a w := D.unique_off h no
        have ev : v = w := E.inj (congrArg Subtype.val e)
        exact no (ev ▸ hv)
      change polar center _ _ = polar center _ _
      rw [onRim v hv,onRim w hw,polar_zero,polar_zero]
    · exact congrArg π (E.inj (congrArg Subtype.val (D.unique_off (x:=a v) (y:=a w) h.symm hv)).symm)
  · let U := interior (range D.b ∪ range E.b) \ D.level (if i then 0 else 1)
    let V := (Subtype.val : D.extSet → S) ⁻¹' U
    have op : IsOpen V := (isOpen_interior.sdiff (D.closed_level _)).preimage continuous_subtypeVal
    have edge_mem (z) : D.edge i z ∈ V := by
      have h : (D.edge i z).val ∈ E.level 0 := by rw [same]; exact ⟨z,rfl⟩
      refine ⟨near h,?_⟩
      rintro ⟨y,hy⟩
      have e : (if i then (0:I) else 1) = (if i then 1 else 0) :=
        congrArg Prod.snd (D.inj hy)
      cases i <;> simp at e
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset ((D.caps.closed _ op.isClosed_compl).isOpen_compl.mem_nhds
      (show D.cap i ∉ D.caps.q '' Vᶜ from ?_)) ?_
    · rintro ⟨x,hx,e⟩
      obtain ⟨z,rfl⟩ := (D.cap_fiber i).mp e
      exact hx (edge_mem z)
    · intro y hy
      obtain ⟨x,rfl⟩ := Quotient.exists_rep y
      have hx : x.val ∈ U := by by_contra h; exact hy ⟨x,h,rfl⟩
      have mem : x.val ∈ range E.b := by
        rcases interior_subset hx.1 with h|h
        · have t : x.val ∈ E.level 0 := by
            rw [same]
            rcases x.property with (n|h0)|h1
            · exact (n h).elim
            · cases i
              · exact h0
              · exact (hx.2 h0).elim
            · cases i
              · exact (hx.2 h1).elim
              · exact h1
          obtain ⟨z,hz⟩ := t
          exact ⟨_,hz⟩
        · exact h
      obtain ⟨v,hv⟩ := mem
      exact ⟨π v,(eq v).trans (congrArg D.caps.q (show a v = x from Subtype.ext hv))⟩

private theorem open_restrict {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {U : Set X} (op : IsOpen U)
    (inside : ∀ x ∈ U, f x ∈ interior (range f)) :
    IsOpenEmbedding (fun x : U => f x.val) := by
  refine ⟨hf.comp .subtypeVal,?_⟩
  obtain ⟨V,hV,e⟩ := hf.isInducing.isOpen_iff.mp op
  have eq : range (fun x : U => f x.val) = V ∩ interior (range f) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨show x.val ∈ f ⁻¹' V by rw [e]; exact x.property,inside _ x.property⟩
    · rintro ⟨h,g⟩
      obtain ⟨x,rfl⟩ := interior_subset g
      exact ⟨⟨x,by rw [← e]; exact h⟩,rfl⟩
  rw [eq]
  exact hV.inter isOpen_interior

theorem pole_chart (i : Bool) :
    ∃ e : OpenPartialHomeomorph D.caps.Space Plane, D.cap i ∈ e.source := by
  let := D.caps.hausdorff
  obtain ⟨u,inj,hu,near⟩ := D.cap_disk i
  let j := (Subtype.val : UnitDisk → ℂ)
  let U := (j ⁻¹' ball 0 1) ∩ (u ⁻¹' interior (range u))
  have op : IsOpen U := (isOpen_ball.preimage continuous_subtypeVal).inter
    (isOpen_interior.preimage u.continuous)
  have m : center ∈ U := ⟨mem_ball_self one_pos,by rw [← hu] at near; exact near⟩
  let : Nonempty U := ⟨⟨center,m⟩⟩
  have ju : IsOpenEmbedding (fun x : U => j x.val) := by
    refine open_restrict .subtypeVal op (fun x hx => ?_)
    exact interior_maximal (show ball (0:ℂ) 1 ⊆ range j from fun z hz =>
      ⟨⟨z,ball_subset_closedBall hz⟩,rfl⟩) isOpen_ball hx.1
  have uu := open_restrict (u.continuous.isClosedEmbedding inj).isEmbedding op (fun _ h => h.2)
  let a := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let b := (a.isOpenEmbedding.comp ju).toOpenPartialHomeomorph _
  refine ⟨b.liftOpenEmbedding uu,⟨⟨center,m⟩,?_,hu⟩⟩
  exact mem_univ _

theorem caps_chart (y : D.caps.Space) :
    ∃ e : OpenPartialHomeomorph D.caps.Space Plane, y ∈ e.source := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep y
  rcases x.property with (h|⟨z,h⟩)|⟨z,h⟩
  · let O : TopologicalSpace.Opens S := ⟨(range D.b)ᶜ,(isCompact_range D.b.continuous).isClosed.isOpen_compl⟩
    let p : O := ⟨x.val,h⟩
    exact ⟨(chartAt Plane p).liftOpenEmbedding D.exterior_embedding,⟨p,mem_chart_source _ _,rfl⟩⟩
  · have a : x = D.edge false z := Subtype.ext h.symm
    change ∃ e : OpenPartialHomeomorph D.caps.Space Plane, D.caps.q x ∈ e.source
    rw [a,D.cap_eq]; exact D.pole_chart false
  · have a : x = D.edge true z := Subtype.ext h.symm
    change ∃ e : OpenPartialHomeomorph D.caps.Space Plane, D.caps.q x ∈ e.source
    rw [a,D.cap_eq]; exact D.pole_chart true

/-- The collapsed space is a surface, possibly disconnected. -/
@[instance_reducible] def capsChartedSpace : ChartedSpace Plane D.caps.Space :=
  ⟨range (fun y => (D.caps_chart y).choose),fun y => (D.caps_chart y).choose,
    fun y => (D.caps_chart y).choose_spec,fun y => mem_range_self y⟩

/-- In particular each path component is a surface. -/
@[instance_reducible] def componentChartedSpace (y : D.caps.Space) : ChartedSpace Plane (pathComponent y) := by
  letI := D.capsChartedSpace
  exact TopologicalSpace.Opens.instChartedSpace (H:=Plane)
    ⟨pathComponent y,(D.clopen_component y).isOpen⟩

end Cut
end Surface.Epstein
end

open Surface.Epstein
#print axioms Cut.cap_disk
#print axioms Cut.capsChartedSpace
#print axioms Cut.componentChartedSpace
