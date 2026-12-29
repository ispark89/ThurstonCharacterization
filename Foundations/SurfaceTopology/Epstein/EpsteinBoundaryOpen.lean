/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinBoundaryAtlas

/-! The injective strip is open away from its outer edge.
At the boundary reflect across the boundary axis and use two-dimensional
invariance of domain, already proved in SurfaceInvariance. -/
@[expose] public section
open Surface.Disk
open Set Function Filter Topology Surface Thurston Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S] {B : Set S}

def prodPlane : (ℝ × ℝ) ≃ₜ Plane :=
  Complex.equivRealProdCLM.toHomeomorph.symm.trans Complex.orthonormalBasisOneI.repr.toHomeomorph

@[instance_reducible] def BoundaryCharts.productAtlas (h : BoundaryCharts B) : ChartedSpace Plane (B × ℝ) := by
  letI := h.boundaryAtlas
  exact {
    atlas := univ
    chartAt := fun z => ((chartAt ℝ z.1).prod (chartAt ℝ z.2)).transHomeomorph prodPlane
    mem_chart_source := fun z => ⟨mem_chart_source ℝ z.1,mem_chart_source ℝ z.2⟩
    chart_mem_atlas := fun _ => mem_univ _ }

def foldHeight (t : ℝ) : I := ⟨min |t| 1,le_min (abs_nonneg _) zero_le_one,min_le_right _ _⟩
theorem continuous_foldHeight : Continuous foldHeight := by
  apply Continuous.subtype_mk
  exact continuous_abs.min continuous_const
theorem foldHeight_of_mem (t : I) : foldHeight t.val = t :=
  Subtype.ext (by change min |t.val| 1 = t.val; rw [abs_of_nonneg t.property.1,min_eq_left t.property.2])

def foldBand (z : B × ℝ) : B × I := (z.1,foldHeight z.2)
omit [T2Space S] in
theorem continuous_foldBand : Continuous (foldBand (B := B)) :=
  continuous_fst.prodMk (continuous_foldHeight.comp continuous_snd)

theorem BoundaryCharts.open_strip_image [ChartedSpace Plane ↥(Bᶜ)]
    (h : BoundaryCharts B) {e : B × I → S} (ce : Continuous e) (ie : Injective e)
    (zero : ∀ x, e (x,0) = x.val)
    (into : ∀ x (t : I), 0 < t.val → e (x,t) ∈ Bᶜ)
    {O : Set (B × I)} (op : IsOpen O) (top : ∀ z ∈ O, z.2.val < 1) :
    IsOpen (e '' O) := by
  classical
  let := h.productAtlas
  let : ChartedSpace Plane (ℝ × ℝ) := prodPlane.symm.chartedSpace
  let g : B × ℝ → S := e ∘ foldBand
  have cg : Continuous g := ce.comp continuous_foldBand
  have ht {p : B × ℝ} (m : foldBand p ∈ O) : |p.2| < 1 := by
    have l := top _ m
    change min |p.2| 1 < 1 at l
    exact (min_lt_iff.mp l).resolve_right (lt_irrefl _)
  have hh {p : B × ℝ} (m : foldBand p ∈ O) : (foldHeight p.2).val = |p.2| :=
    min_eq_left (ht m).le
  have nz {p : B × ℝ} (m : foldBand p ∈ O) (n : p.2 ≠ 0) : g p ∈ Bᶜ :=
    into _ _ (by rw [hh m]; exact abs_pos.mpr n)
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨z,zo,rfl⟩
  let a : B × ℝ := (z.1,z.2.val)
  have az : foldBand a = z := Prod.ext rfl (foldHeight_of_mem z.2)
  have ao : foldBand a ∈ O := az ▸ zo
  have ga : g a = e z := congrArg e az
  by_cases p : 0 < z.2.val
  · let D : Set (B × ℝ) := foldBand ⁻¹' O ∩ {v | 0 < v.2}
    have dop : IsOpen D := (op.preimage continuous_foldBand).inter (isOpen_lt continuous_const continuous_snd)
    let := restricted_charts dop
    let G (v : D) : ↥(Bᶜ) := ⟨g v.val,nz v.property.1 v.property.2.ne'⟩
    have cG : Continuous G := (cg.comp continuous_subtypeVal).subtype_mk _
    have iG : Injective G := by
      intro v w eq
      have b := ie (congrArg Subtype.val eq)
      have s := congrArg (fun x : B × I => x.2.val) b
      change (foldHeight v.val.2).val = (foldHeight w.val.2).val at s
      rw [hh v.property.1,hh w.property.1,abs_of_pos v.property.2,abs_of_pos w.property.2] at s
      exact Subtype.ext (Prod.ext (congrArg (fun q : B × I => q.1) b) s)
    have img : IsOpen (range G) := by
      rw [← image_univ]
      exact surface_invariance_of_domain isOpen_univ cG.continuousOn iG.injOn
    have oo := h.closed.isOpen_compl.isOpenMap_subtypeVal _ img
    apply mem_of_superset (oo.mem_nhds ?_) 
    · rintro _ ⟨v,hv,rfl⟩
      obtain ⟨w,rfl⟩ := hv
      exact ⟨foldBand w.val,w.property.1,rfl⟩
    · exact ⟨G ⟨a,ao,p⟩,mem_range_self _,ga⟩
  · have tz : z.2 = 0 := Subtype.ext (le_antisymm (le_of_not_gt p) z.2.property.1)
    have ez : e z = z.1.val := by rw [show z = (z.1,0) from Prod.ext rfl tz,zero]
    obtain ⟨c,src,cz,core⟩ := h.chart z.1
    let D : Set (B × ℝ) := foldBand ⁻¹' O ∩ g ⁻¹' c.source
    have dop : IsOpen D := (op.preimage continuous_foldBand).inter (c.open_source.preimage cg)
    let := restricted_charts dop
    let w (v : D) := (c (g v.val)).val
    have cw : Continuous w :=
      continuous_subtypeVal.comp (c.continuousOn.comp_continuous (cg.comp continuous_subtypeVal)
        (fun v => v.property.2))
    have wnn (v : D) : 0 ≤ (w v).1 := (c (g v.val)).property
    have wpos (v : D) (n : v.val.2 ≠ 0) : 0 < (w v).1 := by
      apply lt_of_le_of_ne (wnn v)
      intro eq
      exact nz v.property.1 n ((core _ v.property.2).mpr eq.symm)
    have wzero (v : D) (n : v.val.2 = 0) : (w v).1 = 0 := by
      apply (core _ v.property.2).mp
      have eq : foldHeight v.val.2 = 0 := Subtype.ext (by simp [foldHeight,n])
      change e (v.val.1,foldHeight v.val.2) ∈ B
      rw [eq,zero]
      exact v.val.1.property
    let F (v : D) : ℝ × ℝ := if 0 ≤ v.val.2 then w v else (-(w v).1,(w v).2)
    have cF : Continuous F := Continuous.if_le cw (cw.fst.neg.prodMk cw.snd)
      continuous_const (continuous_snd.comp continuous_subtypeVal)
      (fun v eq => Prod.ext (by rw [wzero v eq.symm,neg_zero]) rfl)
    have fsign (v : D) : 0 ≤ (F v).1 ↔ 0 ≤ v.val.2 := by
      by_cases m : 0 ≤ v.val.2
      · simp only [F,ite_eq_left m]; exact ⟨fun _ => m,fun _ => wnn v⟩
      · simp only [F,ite_eq_right m]
        exact ⟨fun l => ((not_le.mpr (neg_neg_of_pos (wpos v (lt_of_not_ge m).ne))) l).elim,fun l => (m l).elim⟩
    have iF : Injective F := by
      intro v u eq
      have sg : 0 ≤ v.val.2 ↔ 0 ≤ u.val.2 :=
        (fsign v).symm.trans (eq ▸ fsign u)
      have we : w v = w u := by
        by_cases m : 0 ≤ v.val.2
        · simpa only [F,ite_eq_left m,ite_eq_left (sg.mp m)] using eq
        · have q := mt sg.mpr m
          simp only [F,ite_eq_right m,ite_eq_right q] at eq
          exact Prod.ext (neg_injective (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
      have ge : g v.val = g u.val :=
        c.injOn v.property.2 u.property.2 (Subtype.ext we)
      have b := ie ge
      have s := congrArg (fun x : B × I => x.2.val) b
      change (foldHeight v.val.2).val = (foldHeight u.val.2).val at s
      rw [hh v.property.1,hh u.property.1] at s
      have se : v.val.2 = u.val.2 := by
        by_cases m : 0 ≤ v.val.2
        · rwa [abs_of_nonneg m,abs_of_nonneg (sg.mp m)] at s
        · rw [abs_of_neg (lt_of_not_ge m),abs_of_neg (lt_of_not_ge (mt sg.mpr m))] at s
          exact neg_injective s
      exact Subtype.ext (Prod.ext (congrArg (fun q : B × I => q.1) b) se)
    have img : IsOpen (range F) := by
      rw [← image_univ]
      exact surface_invariance_of_domain isOpen_univ cF.continuousOn iF.injOn
    let V : Set S := c.source ∩ c ⁻¹' (Subtype.val ⁻¹' range F)
    have vo : IsOpen V := c.isOpen_inter_preimage (img.preimage continuous_subtypeVal)
    have am : a ∈ D := ⟨ao,by change g a ∈ c.source; rw [ga,ez]; exact src⟩
    have vz : e z ∈ V := by
      refine ⟨ez ▸ src,?_⟩
      refine ⟨⟨a,am⟩,?_⟩
      have an : 0 ≤ a.2 := z.2.property.1
      simp only [F,ite_eq_left an,w,ga]
    refine mem_of_superset (vo.mem_nhds vz) ?_
    rintro y ⟨ys,v,ev⟩
    have non : 0 ≤ v.val.2 := (fsign v).mp (ev ▸ (c y).property)
    have eq : w v = (c y).val := by simpa only [F,ite_eq_left non] using ev
    exact ⟨foldBand v.val,v.property.1,c.injOn v.property.2 ys (Subtype.ext eq)⟩

/-- The boundary collaring theorem for second-countable Hausdorff surfaces:
an open embedding of the boundary times the half-open unit interval,
fixing the boundary and sending positive heights into the interior. -/
theorem _root_.Surface.Collar.boundary_collaring [SecondCountableTopology S] [ChartedSpace Plane ↥(Bᶜ)]
    (h : BoundaryCharts B) :
    ∃ e : {z : B × I // z.2.val < 1} → S, IsOpenEmbedding e ∧
      (∀ x : B, e ⟨(x,0),by norm_num⟩ = x.val) ∧
      ∀ z, 0 < z.val.2.val → e z ∈ Bᶜ := by
  obtain ⟨E⟩ := h.exhaustion
  obtain ⟨e,ce,ie,z,into⟩ := h.exhaustion_strip E
  let W : Set (B × I) := {q | q.2.val < 1}
  have wo : IsOpen W := isOpen_lt (continuous_subtypeVal.comp continuous_snd) continuous_const
  let G : W → S := e ∘ Subtype.val
  refine ⟨G,IsOpenEmbedding.of_continuous_injective_isOpenMap
    (ce.comp continuous_subtypeVal) (ie.comp Subtype.val_injective) ?_,z,fun q => into _ _⟩
  intro O op
  have eq : G '' O = e '' (Subtype.val '' O) := by rw [image_image]; rfl
  rw [eq]
  exact h.open_strip_image ce ie z into (wo.isOpenMap_subtypeVal O op)
    (by rintro _ ⟨q,_,rfl⟩; exact q.property)

/-- Usual product parametrization of the collar. -/
def collarParameter (B : Set S) :
    (B × ↥(Ico (0:ℝ) 1)) ≃ₜ {z : B × I // z.2.val < 1} where
  toFun z := ⟨(z.1,⟨z.2.val,z.2.property.1,z.2.property.2.le⟩),z.2.property.2⟩
  invFun z := (z.val.1,⟨z.val.2.val,z.val.2.property.1,z.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)
  continuous_invFun := (continuous_fst.comp continuous_subtypeVal).prodMk
    ((continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)

/-- Boundary collaring in the standard domain ∂S × [0,1). -/
theorem _root_.Surface.Collar.boundary_collaring_product [SecondCountableTopology S] [ChartedSpace Plane ↥(Bᶜ)]
    (h : BoundaryCharts B) :
    ∃ e : B × ↥(Ico (0:ℝ) 1) → S, IsOpenEmbedding e ∧
      (∀ x : B, e (x,⟨0,le_rfl,zero_lt_one⟩) = x.val) ∧
      ∀ x (t : ↥(Ico (0:ℝ) 1)), 0 < t.val → e (x,t) ∈ Bᶜ := by
  obtain ⟨e,op,z,inn⟩ := Surface.Collar.boundary_collaring h
  exact ⟨e ∘ collarParameter B,op.comp (collarParameter B).isOpenEmbedding,z,fun x t =>
    inn (collarParameter B (x,t))⟩

end Surface.Epstein
end
