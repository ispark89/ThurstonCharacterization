/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Bigon.BigonRemoval
public import Foundations.SurfaceTopology.Separation.SphereSchoenflies

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Surface.Separation Surface.Curves
/-! # Transverse crossings of compact curves -/
open Set Function Surface Thurston Thurston.Sphere Topology Filter
open scoped unitInterval Thurston.Sphere OnePoint
noncomputable section
namespace Surface.Intersection
open Pants

variable {S : Type} [TopologicalSpace S] {C D : Set S}

/-- A single crossing is isolated in the intersection. -/
theorem _root_.Surface.Bigon.CrossesLocally.discrete (cross : CrossesLocally C D) : IsDiscrete (C ∩ D) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨e,src,center,fc,fd⟩ := cross x hx
  obtain ⟨U,hU,op,xU⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds src) (fc.and fd))
  refine ⟨U,op,Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨xU,hx⟩)⟩
  rintro y ⟨hy,hyc,hyd⟩
  obtain ⟨ys,cy,dy⟩ := hU hy
  exact e.injOn ys src ((Prod.ext (dy.mp hyd) (cy.mp hyc)).trans center.symm)

/-- Compact curves in crossing position meet only finitely often. -/
theorem _root_.Surface.Bigon.CrossesLocally.finite [T2Space S] (cross : CrossesLocally C D)
    (hc : IsCompact C) (hd : IsCompact D) : (C ∩ D).Finite :=
  (hc.inter hd).finite cross.discrete

/-- At a crossing, any component of the complement of the second
curve accumulating at the crossing is approached on the first curve. -/
theorem _root_.Surface.Bigon.CrossesLocally.approach (cross : CrossesLocally C D) {x z : S} (hx : x ∈ C ∩ D)
    (cl : x ∈ closure (connectedComponentIn Dᶜ z)) :
    x ∈ closure (C ∩ connectedComponentIn Dᶜ z) := by
  apply mem_closure_iff_nhds.mpr
  intro O hO
  obtain ⟨e,src,center,fc,fd⟩ := cross x hx
  have targ : (0,0) ∈ e.target := center ▸ e.map_source src
  have orig : e.symm (0,0) = x := by rw [← center,e.left_inv src]
  have nb := (e.continuousAt_symm targ).preimage_mem_nhds
    (show O ∩ {p | (p ∈ C ↔ (e p).2 = 0) ∧ (p ∈ D ↔ (e p).1 = 0)} ∈ 𝓝 (e.symm (0,0))
      from orig.symm ▸ inter_mem hO (fc.and fd))
  obtain ⟨U,u,V,v,sub⟩ := mem_nhds_prod_iff.mp (inter_mem (e.open_target.mem_nhds targ) nb)
  obtain ⟨r,rp,rv⟩ := Metric.mem_nhds_iff.mp v
  have n : U ×ˢ Metric.ball (0:ℝ) r ∈ 𝓝 (e x) := by
    rw [center]
    exact mem_nhds_prod_iff.mpr ⟨_,u,_,Metric.ball_mem_nhds _ rp,Set.Subset.rfl⟩
  obtain ⟨y,⟨ys,yu⟩,yz⟩ := mem_closure_iff_nhds.mp cl _
    (inter_mem (e.open_source.mem_nhds src) ((e.continuousAt src).preimage_mem_nhds n))
  let a := (e y).1
  let f (t : ℝ) := e.symm (a,t)
  have info (t : ℝ) (ht : t ∈ Metric.ball (0:ℝ) r) :
      (a,t) ∈ e.target ∧ f t ∈ O ∧
        (f t ∈ C ↔ (e (f t)).2 = 0) ∧ (f t ∈ D ↔ (e (f t)).1 = 0) :=
    sub (show (a,t) ∈ U ×ˢ V from ⟨yu.1,rv ht⟩)
  have ev (t : ℝ) (ht : t ∈ Metric.ball (0:ℝ) r) : e (f t) = (a,t) :=
    e.right_inv (info t ht).1
  have hy : f (e y).2 = y := e.left_inv ys
  have nz : a ≠ 0 := by
    intro bad
    apply connectedComponentIn_subset Dᶜ z yz
    rw [← hy]
    exact (info _ yu.2).2.2.2.mpr ((congrArg Prod.fst (ev _ yu.2)).trans bad)
  have conn : IsPreconnected (f '' Metric.ball (0:ℝ) r) :=
    (convex_ball _ _).isPreconnected.image f (e.continuousOn_symm.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => (info t ht).1))
  have inComp : f '' Metric.ball (0:ℝ) r ⊆ connectedComponentIn Dᶜ y := by
    apply conn.subset_connectedComponentIn ⟨_,yu.2,hy⟩
    rintro _ ⟨t,ht,rfl⟩ h
    exact nz ((congrArg Prod.fst (ev _ ht)).symm.trans ((info t ht).2.2.2.mp h))
  have zero : (0:ℝ) ∈ Metric.ball (0:ℝ) r := Metric.mem_ball_self rp
  refine ⟨f 0,(info _ zero).2.1,(info _ zero).2.2.1.mpr (congrArg Prod.snd (ev _ zero)),?_⟩
  rw [connectedComponentIn_eq yz]
  exact inComp ⟨0,zero,rfl⟩

/-- Each complementary component of a Jordan circle on the sphere
accumulates at every point of that circle. -/
theorem circle_subset_closure_side {D : Set Y} (hd : Nonempty (D ≃ₜ Circle))
    {z : Y} (hz : z ∈ Dᶜ) : D ⊆ closure (side D z) := by
  obtain ⟨a,ac,az⟩ := round_sphere_at hd hz
  let f : ℂ → Y := a.symm ∘ fromNorth
  have cf : Continuous f := a.symm.continuous.comp continuous_fromNorth
  have sub : f '' Metric.ball (0:ℂ) 1 ⊆ side D z := by
    have f0 : f 0 = z := by simp [f,fromNorth,← az]
    apply ((convex_ball _ _).isPreconnected.image f cf.continuousOn).subset_connectedComponentIn
      ⟨0,Metric.mem_ball_self zero_lt_one,f0⟩
    rintro _ ⟨w,hw,rfl⟩ hx
    have h : fromNorth w ∈ a '' D := ⟨_,hx,a.apply_symm_apply _⟩
    rw [ac] at h
    obtain ⟨u,hu,eq⟩ := h
    by_cases nz : w = 0
    · simp [fromNorth,nz] at eq
    rw [fromNorth,ite_eq_right nz] at eq
    have e := OnePoint.coe_injective eq
    rw [mem_sphere_zero_iff_norm,e,norm_inv] at hu
    rw [Metric.mem_ball,dist_zero_right] at hw
    exact hw.ne (inv_eq_one.mp hu)
  intro x hx
  have ax : a x ∈ OnePoint.some '' Metric.sphere (0:ℂ) 1 := ac ▸ mem_image_of_mem a hx
  obtain ⟨u,hu,eu⟩ := ax
  rw [mem_sphere_zero_iff_norm] at hu
  have un : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact zero_lt_one)
  apply closure_mono sub
  apply image_closure_subset_closure_image cf
  refine ⟨u⁻¹,?_,?_⟩
  · rw [closure_ball _ one_ne_zero,Metric.mem_closedBall,dist_zero_right,norm_inv,hu,inv_one]
  · simp [f,fromNorth,inv_ne_zero un,eu]

/-- A transverse circle crosses into each side of a Jordan curve. -/
theorem _root_.Surface.Bigon.CrossesLocally.both {C D : Set Y} (cross : CrossesLocally C D)
    (hd : Nonempty (D ≃ₜ Circle)) (ne : (C ∩ D).Nonempty) :
    ∀ z ∈ Dᶜ, (C ∩ Pants.side D z).Nonempty := by
  intro z hz
  obtain ⟨x,hx⟩ := ne
  exact (mem_closure_iff_nhds.mp (cross.approach hx (circle_subset_closure_side hd hz hx.2))
    _ univ_mem).mono inter_subset_right

end Surface.Intersection
end
