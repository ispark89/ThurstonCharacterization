/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.PlanarGerm
public import TeichmullerSpace.StandardSphere

@[expose] public section
/-! # Smoothing the unmarked sphere class

A positive local germ can be cancelled by a disk-supported isotopy.
On the sphere the entire residual map then lies in a complementary
Jordan disk, where the Alexander trick applies once more. -/
open Set Function Topology Filter Metric Surface Thurston Thurston.Sphere
open scoped unitInterval OnePoint Thurston.Sphere
noncomputable section
namespace Surface.Disk

/-- Cancel a positive germ by an isotopy supported in the outer cell.
The homotopy is only needed on a punctured neighborhood of its center.
The output fixes a whole disk and the correction is the identity
outside the interior of the outer cell. -/
theorem IsotopyCell.cancel_positive_germ {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] (O : IsotopyCell S) (h : S ≃ₜ S) {p : S}
    (center : (O.e diskCenter).val = p) (hp : h p = p)
    (same : SameOrientation p O.coordinate (O.coordinate ∘ h)) :
    ∃ (B : IsotopyCell S) (k : S ≃ₜ S), p ∈ interior B.A ∧ B.A ⊆ interior O.A ∧
      SurfaceIsotopicRel h.toContinuousMap k.toContinuousMap ∅ ∧
      (∀ x ∈ B.A, k x = x) ∧ ∀ x, h x ∉ interior O.A → k x = h x := by
  obtain ⟨B,u,pb,bs,iso,fix,away⟩ := O.cancel_positive_partial_germ
    h.toOpenPartialHomeomorph (mem_univ p) center hp same
  exact ⟨B,h.trans u,pb,bs,iso.precomposeHomeo h (by simp [MapsTo]),fix,
    fun x hx => away (h x) hx⟩

/-- The complementary closed disk inherits the same Jordan boundary. -/
theorem IsotopyCell.sphere_complementary_disk (B : IsotopyCell Y) {r : Y} (hr : r ∉ B.A) :
    ∃ C : IsotopyCell Y, C.A = (interior B.A)ᶜ ∧ frontier C.A = frontier B.A := by
  have hc : r ∉ frontier B.A := fun hx => hr (B.closed.closure_subset hx.1)
  have disk := closed_jordan_disk B.boundary_jordan hc
  rw [sphere_cell_outside_side B hr,closure_compl] at disk
  obtain ⟨e,bd⟩ := disk
  have fe : frontier (interior B.A)ᶜ = frontier B.A := by
    rw [frontier_compl,frontier,frontier,B.regular,interior_interior,B.closed.closure_eq]
  exact ⟨⟨_,e,fun z => by rw [fe]; exact bd z⟩,rfl,fe⟩

/-- A sphere homeomorphism fixing an embedded disk is isotopic to
the identity by the Alexander trick on its complementary disk. -/
theorem sphere_isotopic_of_fixed_cell (B : IsotopyCell Y) {r : Y} (hr : r ∉ B.A)
    (k : Y ≃ₜ Y) (fix : ∀ x ∈ B.A, k x = x) :
    SurfaceIsotopicRel (Homeomorph.refl Y).toContinuousMap k.toContinuousMap ∅ := by
  obtain ⟨C,ca,cf⟩ := B.sphere_complementary_disk hr
  have eq : k '' interior B.A = interior B.A :=
    Set.image_congr (g := id) (fun x hx => fix x (interior_subset hx)) |>.trans (image_id _)
  have pres : k '' C.A = C.A := by rw [ca,k.image_compl,eq]
  have bd : ∀ x ∈ frontier C.A, k x = x := by
    rw [cf]
    exact fun x hx => fix x (B.closed.closure_subset hx.1)
  obtain ⟨u,iso,inside,outside⟩ := C.restrict_isotopic (P := ∅) k pres bd (by simp) (by simp)
  have uk : u = k := by
    ext x
    by_cases hx : x ∈ C.A
    · exact inside x hx
    · rw [outside x hx]
      rw [ca,mem_compl_iff,not_not] at hx
      exact (fix x (interior_subset hx)).symm
  rwa [uk] at iso

/-- The orientation test at one fixed point suffices to trivialize
the entire unmarked mapping class of the sphere. -/
theorem sphere_isotopic_of_sameOrientation (h : Y ≃ₜ Y)
    (hz : h ((0 : ℂ) : Y) = ((0 : ℂ) : Y))
    (same : SameOrientation ((0 : ℂ) : Y) south (south ∘ h)) :
    SurfaceIsotopicRel (Homeomorph.refl Y).toContinuousMap h.toContinuousMap ∅ := by
  have subS : (UnitDisk : Set ℂ) ⊆ south.target := by
    intro z _
    exact south.map_source (show (z:Y) ∈ south.source from by
      rw [south_source]; exact OnePoint.coe_ne_infty _)
  obtain ⟨O,oe,ov,oi⟩ := chart_isotopyCell south subS
  let p : Y := ((0 : ℂ) : Y)
  have center : (O.e diskCenter).val = p := ov diskCenter
  have op : p ∈ interior O.A := by
    rw [← center,oi]
    simp [diskCenter]
  have co : south =ᶠ[𝓝 p] O.coordinate := by
    filter_upwards [mem_interior_iff_mem_nhds.mp op] with x hx
    rw [O.coordinate_of_mem hx]
    have e : x = ((O.e.symm ⟨x,hx⟩).val : Y) :=
      (congrArg Subtype.val (O.e.apply_symm_apply ⟨x,hx⟩)).symm.trans (ov _)
    exact (congrArg south e).trans (south_coe _)
  have ho : Tendsto h (𝓝 p) (𝓝 p) := h.continuous.continuousAt.tendsto.trans
    (by rw [show h p = p from hz])
  obtain ⟨B,k,_,bs,iso,fix,_⟩ := O.cancel_positive_germ h center hz
    (same.congr co (co.comp_tendsto ho))
  have inf : (∞ : Y) ∉ B.A := by
    intro m
    have mem := interior_subset (bs m)
    rw [oe] at mem
    obtain ⟨z,_,e⟩ := mem
    exact OnePoint.coe_ne_infty z e
  obtain ⟨G,g⟩ := iso
  exact (sphere_isotopic_of_fixed_cell B inf k fix).trans ⟨G.symm,fun t => g (σ t)⟩

end Surface.Disk
end
