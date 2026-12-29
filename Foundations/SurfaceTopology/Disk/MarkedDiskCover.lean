/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.FiniteDiskIsotopy
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

@[expose] public section
open Set Surface Thurston Topology Metric Function
noncomputable section
namespace Surface.Disk

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- A coordinate chart containing the closed unit disk gives an isotopy
cell, with the boundary and the interior identified exactly. -/
theorem chart_isotopyCell (a : OpenPartialHomeomorph S ℂ)
    (sub : (UnitDisk : Set ℂ) ⊆ a.target) :
    ∃ D : IsotopyCell S, D.A = a.symm '' UnitDisk ∧
      (∀ z : UnitDisk, (D.e z).val = a.symm z.val) ∧
      ∀ z : UnitDisk, (D.e z).val ∈ interior D.A ↔ ‖z.val‖ < 1 := by
  let A := a.symm '' UnitDisk
  let j : UnitDisk → S := fun z => a.symm z.val
  have cj : Continuous j := (a.symm.continuousOn.mono sub).domRestrict
  have ij : Injective j := fun x y h =>
    Subtype.ext (a.symm.injOn (sub x.property) (sub y.property) h)
  have rg : range j = A := by
    ext x
    exact ⟨fun ⟨z,h⟩ => ⟨z.val,z.property,h⟩,fun ⟨z,h,e⟩ => ⟨⟨z,h⟩,e⟩⟩
  let e : UnitDisk ≃ₜ A :=
    (cj.isClosedEmbedding ij).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rg)
  have im : a.symm.IsImage UnitDisk A := by
    intro z hz
    exact ⟨fun ⟨w,hw,h⟩ => (a.symm.injOn (sub hw) hz h) ▸ hw,
      fun h => mem_image_of_mem _ h⟩
  have bd (z : UnitDisk) : (e z).val ∈ frontier A ↔ ‖z.val‖ = 1 := by
    change a.symm z.val ∈ frontier A ↔ _
    rw [im.frontier (sub z.property), frontier_closedBall (0:ℂ) one_ne_zero,
      mem_sphere_zero_iff_norm]
  refine ⟨⟨A,e,bd⟩,rfl,fun _ => rfl,?_⟩
  intro z
  change a.symm z.val ∈ interior A ↔ _
  rw [im.interior (sub z.property),interior_closedBall (0:ℂ) one_ne_zero,
    mem_ball_zero_iff]

variable [ChartedSpace Plane S]

/-- Arbitrarily small marked chart disks: only the center can be a mark.
The ambient neighborhood may be prescribed independently. -/
theorem marked_cell_basis {P O : Set S} (fin : P.Finite) {x : S}
    (op : IsOpen O) (hx : x ∈ O) :
    ∃ D : IsotopyCell S, x ∈ interior D.A ∧ D.A ⊆ O ∧
      (∀ y : D.A, y.val ∈ P → D.e.symm y = diskCenter) ∧
      (D.e diskCenter).val = x := by
  let a := (chartAt Plane x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  have ax : x ∈ a.source := mem_chart_source _ _
  let V := O \ (P \ {x})
  have vo : IsOpen V := op.sdiff (fin.subset sdiff_subset).isClosed
  have xv : x ∈ V := ⟨hx,by simp⟩
  let T := a.target ∩ a.symm ⁻¹' V
  have to' : IsOpen T := a.symm.continuousOn.isOpen_inter_preimage a.open_target vo
  have m : a x ∈ T := ⟨a.map_source ax,by simpa only [mem_preimage,a.left_inv ax] using xv⟩
  obtain ⟨r,rp,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (to'.mem_nhds m)
  let h : ℂ ≃ₜ ℂ := (Homeomorph.mulRight₀ (r:ℂ) (by exact_mod_cast rp.ne')).trans
    (Homeomorph.addRight (a x))
  have hb (z : ℂ) (hz : z ∈ UnitDisk) : h z ∈ closedBall (a x) r := by
    change dist (z * (r:ℂ) + a x) (a x) ≤ r
    rw [dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    exact mul_le_of_le_one_left rp.le (mem_closedBall_zero_iff.mp hz)
  let b := a.transHomeomorph h.symm
  have sub : (UnitDisk : Set ℂ) ⊆ b.target := by
    intro z hz
    exact (hr (hb z hz)).1
  obtain ⟨D,reg,ev,ins⟩ := chart_isotopyCell b sub
  have base (z : UnitDisk) : (D.e z).val = a.symm (h z.val) := ev z
  have c : (D.e diskCenter).val = x := by
    rw [base]
    change a.symm (0 * (r:ℂ) + a x) = x
    rw [zero_mul,zero_add,a.left_inv ax]
  refine ⟨D,?_,?_,?_,c⟩
  · rw [← c,ins]
    simp [diskCenter]
  · intro y hy
    obtain ⟨z,e⟩ := D.e.surjective ⟨y,hy⟩
    have mem := (hr (hb z.val z.property)).2
    change a.symm (h z.val) ∈ V at mem
    rw [← base z,e] at mem
    exact mem.1
  · intro y hp
    let z := D.e.symm y
    have e : D.e z = y := D.e.apply_symm_apply _
    have mem := (hr (hb z.val z.property)).2
    change a.symm (h z.val) ∈ V at mem
    rw [← base z,e] at mem
    have yx : y.val = x := by
      by_contra ne
      exact mem.2 ⟨hp,ne⟩
    have same : y = D.e diskCenter := Subtype.ext (yx.trans c.symm)
    rw [same,D.e.symm_apply_apply]

/-- Compactness gives a finite marked disk cover by the interiors.
This is an actual cover, not yet a cellular decomposition: interiors
of different disks may overlap. -/
theorem finite_marked_disk_cover [CompactSpace S] {P : Set S} (fin : P.Finite) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → IsotopyCell S),
      (∀ x : S, ∃ i, x ∈ interior (D i).A) ∧
      ∀ i (y : (D i).A), y.val ∈ P → (D i).e.symm y = diskCenter := by
  classical
  choose D mem sub marks center using fun x : S =>
    marked_cell_basis fin isOpen_univ (mem_univ x)
  have cov : (univ : Set S) ⊆ ⋃ x, interior (D x).A :=
    fun x _ => mem_iUnion.mpr ⟨x,mem x⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x => interior (D x).A) (fun _ => isOpen_interior) cov
  refine ⟨F, inferInstance,fun i => D i.val,?_,fun i => marks i.val⟩
  intro x
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hF (mem_univ x))
  obtain ⟨h,hm⟩ := mem_iUnion.mp hi
  exact ⟨⟨i,h⟩,hm⟩

end Surface.Disk
end
