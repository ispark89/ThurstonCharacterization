/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.VertexOrientation
public import TeichmullerSpace.Orientation

@[expose] public section
/-! # Extension of positive partial homeomorphisms

The local logarithm defining the orientation supplies a homotopy
on a sufficiently small circle. The annulus theorem turns that
homotopy into an extension fixed on the prescribed outer boundary.
The Alexander trick gives an ambient isotopy of the correction. -/
open Set Function Topology Filter Metric Surface Surface.Disk Thurston
open scoped unitInterval
noncomputable section
namespace Surface.Disk

/-- Cancel a positive germ by an isotopy supported in the outer cell.
The homotopy is only needed on a punctured neighborhood of its center.
The correction agrees with the inverse on the image of a whole disk
and is the identity outside the interior of the outer cell. -/
theorem IsotopyCell.cancel_positive_partial_germ {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] (O : IsotopyCell S) (h : OpenPartialHomeomorph S S)
    {p : S} (src : p ∈ h.source)
    (center : (O.e diskCenter).val = p) (hp : h p = p)
    (same : SameOrientation p O.coordinate (O.coordinate ∘ h)) :
    ∃ (B : IsotopyCell S) (k : S ≃ₜ S), p ∈ interior B.A ∧ B.A ⊆ interior O.A ∧
      SurfaceIsotopicRel (Homeomorph.refl S).toContinuousMap k.toContinuousMap ∅ ∧
      (∀ x ∈ B.A, k (h x) = x) ∧ ∀ x ∉ interior O.A, k x = x := by
  have op : p ∈ interior O.A := by
    rw [← center,O.interior_iff]
    simp [diskCenter]
  have zero : O.coordinate p = 0 := by
    rw [← center,O.coordinate_of_mem (O.e diskCenter).property,O.e.symm_apply_apply]
    rfl
  obtain ⟨L,hL⟩ := same
  simp only [comp_apply,hp,zero,sub_zero] at hL
  rw [eventually_nhdsWithin_iff] at hL
  have nh : (interior O.A ∩ h ⁻¹' interior O.A) ∩ h.source ∈ 𝓝 p :=
    inter_mem (inter_mem (isOpen_interior.mem_nhds op)
      ((h.continuousAt src).preimage_mem_nhds
        (isOpen_interior.mem_nhds (by rwa [hp])))) (h.open_source.mem_nhds src)
  obtain ⟨V,sub,vo,pv⟩ := mem_nhds_iff.mp (inter_mem nh hL)
  obtain ⟨B,pb,bv,_,_⟩ := marked_cell_basis (finite_empty : (∅ : Set S).Finite) vo pv
  have srcB : B.A ⊆ h.source := fun _ x => (sub (bv x)).1.2
  have bs : B.A ⊆ interior O.A := fun _ x => (sub (bv x)).1.1.1
  have inc : MapsTo h B.A (interior O.A) := fun _ x => (sub (bv x)).1.1.2
  have im := (B.partial_image h srcB).1
  have pc : p ∈ interior (h '' B.A) := hp ▸ ((im.interior src).mpr pb)
  have rim (x : ↥(frontier B.A)) : x.val ∈ B.A := B.closed.closure_subset x.property.1
  have off (x : ↥(frontier B.A)) : x.val ≠ p := fun eq => x.property.2 (eq.symm ▸ pb)
  have lc : Continuous (fun x : ↥(frontier B.A) => L x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((sub (bv (rim x))).2 (off x)).1.comp continuous_subtypeVal.continuousAt
  have oc : Continuous (fun x : ↥(frontier B.A) => O.coordinate x.val) :=
    O.coordinate_continuousOn.comp_continuous continuous_subtypeVal
      (fun x => interior_subset (bs (rim x)))
  let M (z : I × ↥(frontier B.A)) := O.coordinate z.2.val *
    Complex.exp ((z.1.val : ℂ) * L z.2.val)
  have cm : Continuous M := (oc.comp continuous_snd).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_subtypeVal.comp continuous_fst)).mul (lc.comp continuous_snd)))
  have mn (z : I × ↥(frontier B.A)) : M z ≠ 0 :=
    mul_ne_zero (O.coordinate_ne_zero (interior_subset (bs (rim z.2)))
      (fun eq => off z.2 (eq.trans center))) (Complex.exp_ne_zero _)
  let D : C(I × ↥(frontier B.A), ↥({0}ᶜ : Set ℂ)) :=
    ⟨fun z => ⟨M z,mn z⟩,cm.subtype_mk _⟩
  have d0 (x : ↥(frontier B.A)) : (D (0,x)).val = O.coordinate x.val := by
    change M (0,x) = _
    simp [M]
  have d1 (x : ↥(frontier B.A)) : (D (1,x)).val = O.coordinate (h x.val) := by
    change M (1,x) = _
    simpa [M] using ((sub (bv (rim x))).2 (off x)).2.symm
  let q := h.homeomorphOfImageSubsetSource srcB rfl
  let C : IsotopyCell S := {
    A := h '' B.A
    e := B.e.trans q
    boundary := fun z => (im.frontier (srcB (B.e z).property)).trans (B.boundary z) }
  have cs : C.A ⊆ interior O.A := mapsTo_iff_image_subset.mp inc
  obtain ⟨e,e0,e1⟩ := nested_cell_annulus O C cs
  obtain ⟨f,f0,f1⟩ := nested_cell_annulus O B bs
  obtain ⟨F,bij,inner,outer⟩ := partial_annulus_boundary_interpolation O B h srcB
    (center.symm ▸ pb) (center.symm ▸ pc) D d0 d1 e f e0 e1 f0 f1
  have bd (x : C.A) : x.val ∈ frontier C.A ↔ (q.symm x).val ∈ frontier B.A := by
    obtain ⟨y,rfl⟩ := q.surjective x
    rw [q.symm_apply_apply]
    exact im.frontier (srcB y.property)
  obtain ⟨g,key,fix⟩ := vertex_extension_of_annular_interpolation O C B cs bs q.symm
    e f e0 e1 f0 F bij inner outer
  let G := O.e.trans (g.trans O.e.symm)
  have ff (z : UnitDisk) (hz : ‖z.val‖ = 1) : G z = z := by
    apply O.e.injective
    change O.e (O.e.symm (g (O.e z))) = O.e z
    rw [O.e.apply_symm_apply,fix _ ((O.boundary z).mpr hz)]
  obtain ⟨k,iso,act,away⟩ := disk_supported_isotopy (P := ∅) O.e (by simp)
    (fun z => (O.boundary z).mp) G ff
  have agrees (x : O.A) : k x.val = (g x).val := by
    have eq := act (O.e.symm x)
    change k (O.e (O.e.symm x)).val =
      (O.e (O.e.symm (g (O.e (O.e.symm x))))).val at eq
    simpa only [O.e.apply_symm_apply] using eq
  refine ⟨B,k,pb,bs,iso,fun x hx => ?_,fun x hx => ?_⟩
  · exact (agrees ⟨h x,interior_subset (inc hx)⟩).trans
      ((key ⟨h x,mem_image_of_mem h hx⟩).trans (h.left_inv (srcB hx)))
  · by_cases xO : x ∈ O.A
    · exact (agrees ⟨x,xO⟩).trans (congrArg Subtype.val
        (fix _ ⟨subset_closure xO,hx⟩))
    · exact away x xO

end Surface.Disk

namespace Teichmuller.Gardiner

/-- Extend a positive planar germ fixing its base point, with compact
support in any prescribed open neighborhood. The extension is purely
topological. Its values agree exactly on a neighborhood, with no
regularity imposed away from the germ. -/
theorem extend_positive_germ (e : OpenPartialHomeomorph ℂ ℂ) {z : ℂ}
    (hz : z ∈ e.source) (fix : e z = z) (same : Thurston.SameOrientation z id e)
    {U : Set ℂ} (op : IsOpen U) (zu : z ∈ U) :
    ∃ (g : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ U ∧
      (∀ x ∉ K, g x = x) ∧ g =ᶠ[𝓝 z] e := by
  let : ChartedSpace Plane ℂ := frame.toHomeomorph.symm.chartedSpace
  obtain ⟨r,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds zu)
  have rn : (r : ℂ) ≠ 0 := by exact_mod_cast rp.ne'
  let a := (Homeomorph.mulRight₀ (r : ℂ) rn).trans (Homeomorph.addRight z)
  obtain ⟨O,_,ov,oi⟩ := chart_isotopyCell a.symm.toOpenPartialHomeomorph (subset_univ _)
  have val (w : UnitDisk) : (O.e w).val = w.val * (r : ℂ) + z := ov w
  have center : (O.e diskCenter).val = z := by simp [val,diskCenter]
  have inside : z ∈ interior O.A := by rw [← center,oi]; simp [diskCenter]
  have coord (x : ℂ) (hx : x ∈ O.A) : O.coordinate x * (r : ℂ) = x - z := by
    rw [O.coordinate_of_mem hx,eq_sub_iff_add_eq,← val,O.e.apply_symm_apply]
  have cp : O.coordinate z = 0 := by
    have eq := coord z (interior_subset inside)
    rw [sub_self] at eq
    exact (mul_eq_zero.mp eq).resolve_right rn
  have same' : SameOrientation z O.coordinate (O.coordinate ∘ e) := by
    obtain ⟨L,hL⟩ := same
    have near := mem_interior_iff_mem_nhds.mp inside
    have en : e ⁻¹' O.A ∈ 𝓝 z := (e.continuousAt hz).preimage_mem_nhds (by rwa [fix])
    refine ⟨L,?_⟩
    filter_upwards [hL,mem_nhdsWithin_of_mem_nhds near,mem_nhdsWithin_of_mem_nhds en]
      with x hx xo ex
    refine ⟨hx.1,?_⟩
    simp only [comp_apply,fix,cp,sub_zero]
    apply mul_right_cancel₀ rn
    rw [coord _ ex,mul_right_comm,coord _ xo]
    simpa [fix] using hx.2
  obtain ⟨B,k,zb,_,_,act,away⟩ := O.cancel_positive_partial_germ e hz center fix same'
  refine ⟨k.symm,O.A,isCompact_iff_compactSpace.mpr O.e.compactSpace,?_,?_,?_⟩
  · intro x hx
    apply sub
    obtain ⟨w,hw⟩ := O.e.surjective ⟨x,hx⟩
    have eq : x = w.val * (r : ℂ) + z := (congrArg Subtype.val hw).symm.trans (val w)
    rw [eq,mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos rp]
    exact mul_le_of_le_one_left rp.le (mem_closedBall_zero_iff.mp w.property)
  · intro x hx
    exact k.symm_apply_eq.mpr (away x (fun m => hx (interior_subset m))).symm
  · filter_upwards [mem_interior_iff_mem_nhds.mp zb] with x hx
    exact k.symm_apply_eq.mpr (act x hx).symm

end Teichmuller.Gardiner
end
