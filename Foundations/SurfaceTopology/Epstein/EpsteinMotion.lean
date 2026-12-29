/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.DiskNeighborhood
/-!
# Moving a point along an open subset of a surface

Lift a small planar motion in a single chart. Being related by an ambient
homeomorphism fixing the complement of the open set is then locally constant
on every connected subset.
-/
@[expose] public section
open Surface.Disk
open Set Function Topology Surface Thurston Metric Filter
noncomputable section
namespace Surface.Epstein
open Surface.Curves

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S] {U : Set S}

theorem move_near (op : IsOpen U) {a : S} (ha : a ∈ U) :
    ∀ᶠ b in 𝓝 a, ∃ h : S ≃ₜ S, h a = b ∧ ∀ x ∉ U, h x = x := by
  let c := (chartAt Plane a).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  have hs : a ∈ c.source := mem_chart_source Plane a
  have ca : c.symm (c a) = a := c.left_inv hs
  have ht : c a ∈ c.target ∩ c.symm ⁻¹' U :=
    ⟨c.map_source hs,by rw [mem_preimage,ca]; exact ha⟩
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((c.isOpen_inter_preimage_symm op).mem_nhds ht)
  have src : closedBall (c a) r ⊆ c.target := sub.trans inter_subset_left
  have o := c.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans src)
  filter_upwards [o.mem_nhds ⟨c a,mem_ball_self hr,ca⟩] with b hb
  obtain ⟨z,hz,rfl⟩ := hb
  obtain ⟨g,gz,fix⟩ := Jordan.move_in_ball hz
  obtain ⟨h,hg,off⟩ := lift_ball_homeomorphism c src g fix
  have e := hg (c a) (mem_closedBall_self hr.le)
  rw [ca,gz] at e
  refine ⟨h,e,fun x hx => off x ?_⟩
  rintro ⟨w,hw,rfl⟩
  exact hx (sub (ball_subset_closedBall hw)).2

theorem move_on (op : IsOpen U) {K : Set S} (con : IsPreconnected K) (sub : K ⊆ U)
    {a b : S} (ha : a ∈ K) (hb : b ∈ K) :
    ∃ h : S ≃ₜ S, h a = b ∧ ∀ x ∉ U, h x = x := by
  let P (x y : S) := ∃ h : S ≃ₜ S, h x = y ∧ ∀ z ∉ U, h z = z
  apply con.induction₂ P (fun _ hx => (move_near op (sub hx)).filter_mono nhdsWithin_le_nhds)
    _ _ ha hb
  · rintro x y z _ _ _ ⟨e,ex,ef⟩ ⟨g,gy,gf⟩
    refine ⟨e.trans g,by rw [Homeomorph.trans_apply,ex,gy],fun p hp => ?_⟩
    rw [Homeomorph.trans_apply,ef p hp,gf p hp]
  · rintro x y _ _ ⟨e,ex,ef⟩
    exact ⟨e.symm,e.symm_apply_eq.mpr ex.symm,fun p hp => e.symm_apply_eq.mpr (ef p hp).symm⟩

theorem move_in (op : IsOpen U) {a b : S} (joined : JoinedIn U a b) :
    ∃ h : S ≃ₜ S, h a = b ∧ ∀ x ∉ U, h x = x :=
  move_on op (isPathConnected_pathComponentIn joined.source_mem).isConnected.isPreconnected
    pathComponentIn_subset (JoinedIn.refl joined.source_mem) joined

end Surface.Epstein
end
open Surface.Epstein
#print axioms move_in
