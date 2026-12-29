/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.SphereSchoenflies

@[expose] public section
open HyperbolicSurface.Representatives Surface.Curves
/-! # Intersecting a Jordan domain with an open connected set

If an open connected set cuts out a connected portion of the boundary,
it cuts out a connected portion of either Jordan domain. A hypothetical
separation would give two closed subsets covering the boundary portion.
They must meet, in contradiction with local connectedness from that side.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint
noncomputable section
namespace Surface.Separation
open Pants
variable {U C : Set Y} {p : Y}

/-- A plane chart taking the open unit disk and its boundary to the
specified side of a Jordan curve and the Jordan curve itself. -/
theorem side_disk_chart (hc : Nonempty (C ≃ₜ Circle)) (hp : p ∈ Cᶜ) :
    ∃ k : ℂ → Y, Continuous k ∧ IsOpenMap k ∧ Injective k ∧
      k '' Metric.ball (0:ℂ) 1 = side C p ∧ k '' Metric.sphere (0:ℂ) 1 = C := by
  have other : ∃ q ∈ Cᶜ, p ∉ side C q := by
    obtain ⟨a,ha,b,hb,h⟩ := separation_of_sphere (Homeomorph.refl _) ∅ C hc
      (disjoint_empty C)
    by_contra! no
    apply h
    change b ∈ side C a
    rw [← same (no b hb) (no a ha)]
    exact mem_connectedComponentIn hb
  obtain ⟨q,hq,h⟩ := other
  obtain ⟨e,ec,_,ep⟩ := round_sphere_poles hc hq hp h
  let k : ℂ → Y := e.symm ∘ OnePoint.some
  have ck : Continuous k := e.symm.continuous.comp OnePoint.continuous_coe
  have ok : IsOpenMap k := e.symm.isOpenMap.comp OnePoint.isOpenEmbedding_coe.isOpenMap
  have ik : Injective k := e.symm.injective.comp OnePoint.coe_injective
  have bound : k '' Metric.sphere (0:ℂ) 1 = C := by
    unfold k
    rw [image_comp,← ec,e.image_symm,e.injective.preimage_image]
  let D := k '' Metric.ball (0:ℂ) 1
  have dp : p ∈ D := ⟨0,Metric.mem_ball_self zero_lt_one,e.symm_apply_eq.mpr ep.symm⟩
  have dc : D ⊆ Cᶜ := by
    rw [← bound]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
    obtain rfl := ik eq
    exact (Metric.mem_ball.mp hz).ne (Metric.mem_sphere.mp hw)
  have ds : D ⊆ side C p :=
    ((convex_ball _ _).isPreconnected.image k ck.continuousOn).subset_connectedComponentIn dp dc
  let B := k '' Metric.closedBall (0:ℂ) 1
  have cb : IsClosed B := ((isCompact_closedBall _ _).image ck).isClosed
  have sep : Disjoint D Bᶜ := disjoint_left.mpr fun _ hy =>
    fun h' => h' (image_mono Metric.ball_subset_closedBall hy)
  have sub : side C p ⊆ D ∪ Bᶜ := by
    intro x hx
    by_cases h : x ∈ B
    · left
      obtain ⟨z,hz,rfl⟩ := h
      refine ⟨z,Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hz) ?_),rfl⟩
      intro eq
      apply side_sub p C hx
      rw [← bound]
      exact mem_image_of_mem _ (Metric.mem_sphere.mpr eq)
    · exact Or.inr h
  have sd := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (ok _ Metric.isOpen_ball) cb.isOpen_compl sep sub ⟨p,mem_connectedComponentIn hp,dp⟩
  exact ⟨k,ck,ok,ik,Set.Subset.antisymm ds sd,bound⟩

/-- On either side of a boundary point there are arbitrarily small
connected one-sided neighbourhoods. -/
theorem side_local_connected (hc : Nonempty (C ≃ₜ Circle)) (hp : p ∈ Cᶜ)
    (op : IsOpen U) {x : Y} (hx : x ∈ C ∩ U) :
    x ∈ closure (side C p ∩ U) ∧
    ∃ V : Set Y, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPreconnected (side C p ∩ V) := by
  obtain ⟨k,ck,ok,ik,disk,bound⟩ := side_disk_chart hc hp
  obtain ⟨z,hz,h⟩ : x ∈ k '' Metric.sphere (0:ℂ) 1 := by rw [bound]; exact hx.1
  subst x
  have cl : k z ∈ closure (side C p) := by
    rw [← disk]
    apply image_closure_subset_closure_image ck
    rw [closure_ball _ one_ne_zero]
    exact mem_image_of_mem k (Metric.sphere_subset_closedBall hz)
  constructor
  · rw [inter_comm]
    exact op.inter_closure ⟨hx.2,cl⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (op.preimage ck) z hx.2
  refine ⟨k '' Metric.ball z r,ok _ Metric.isOpen_ball,mem_image_of_mem _ (Metric.mem_ball_self hr),
    image_subset_iff.mpr sub,?_⟩
  rw [← disk,← image_inter ik]
  exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image k ck.continuousOn

private theorem closure_hits_arc {V W : Set Y}
    (hc : Nonempty (C ≃ₜ Circle)) (op : IsOpen U) (con : IsPreconnected U)
    (ov : IsOpen V) (ow : IsOpen W) (cover : side C p ∩ U ⊆ V ∪ W)
    (hv : (side C p ∩ U ∩ V).Nonempty) (hw : (side C p ∩ U ∩ W).Nonempty)
    (apart : ¬ (side C p ∩ U ∩ (V ∩ W)).Nonempty) :
    (C ∩ U ∩ closure (side C p ∩ U ∩ V)).Nonempty := by
  by_contra miss
  obtain ⟨a,ha⟩ := hv
  have incl : U ⊆ side C p ∩ U ∩ V := by
    refine con.subset_of_closure_inter_subset (((open_side_of_circle hc p).inter op).inter ov)
      ⟨a,ha.1.2,ha⟩ ?_
    rintro x ⟨cl,xu⟩
    have xc : x ∈ Cᶜ := fun h => miss ⟨x,⟨h,xu⟩,cl⟩
    obtain ⟨b,bx,hb⟩ := mem_closure_iff.mp cl _ (open_side_of_circle hc x)
      (mem_connectedComponentIn xc)
    have sx : x ∈ side C p := by
      rw [← same bx hb.1.1]
      exact mem_connectedComponentIn xc
    refine ⟨⟨sx,xu⟩,?_⟩
    rcases cover ⟨sx,xu⟩ with xv|xw
    · exact xv
    obtain ⟨y,yw,yv⟩ := mem_closure_iff.mp cl _ ow xw
    exact (apart ⟨y,yv.1,yv.2,yw⟩).elim
  obtain ⟨y,hy,yw⟩ := hw
  exact apart ⟨y,hy,(incl hy.2).2,yw⟩

/-- An open connected set meeting a Jordan curve in a connected set
has connected intersection with either of its sides. This includes the
case of an empty intersection with the curve. -/
theorem side_intersection_connected (hc : Nonempty (C ≃ₜ Circle)) (hp : p ∈ Cᶜ)
    (op : IsOpen U) (con : IsPreconnected U) (arc : IsPreconnected (C ∩ U)) :
    IsPreconnected (side C p ∩ U) := by
  intro V W ov ow cover hv hw
  by_contra apart
  have left := closure_hits_arc hc op con ov ow cover hv hw apart
  have right := closure_hits_arc hc op con ow ov (by rw [union_comm];exact cover) hw hv
    (by rw [inter_comm W V];exact apart)
  have sub : C ∩ U ⊆ closure (side C p ∩ U ∩ V) ∪ closure (side C p ∩ U ∩ W) := by
    rw [← closure_union]
    have all : side C p ∩ U ⊆ (side C p ∩ U ∩ V) ∪ (side C p ∩ U ∩ W) :=
      fun _ h => (cover h).imp (fun m => ⟨h,m⟩) (fun m => ⟨h,m⟩)
    exact fun _ h => closure_mono all (side_local_connected hc hp op h).1
  obtain ⟨x,hx,xv,xw⟩ := isPreconnected_closed_iff.mp arc _ _
    isClosed_closure isClosed_closure sub left right
  obtain ⟨N,on',xn,nu,conn⟩ := (side_local_connected hc hp op hx).2
  obtain ⟨y,yn,hy⟩ := mem_closure_iff.mp xv _ on' xn
  obtain ⟨z,zn,hz⟩ := mem_closure_iff.mp xw _ on' xn
  obtain ⟨w,⟨ws,wn⟩,wv,ww⟩ := conn V W ov ow (fun _ h => cover ⟨h.1,nu h.2⟩)
    ⟨y,⟨hy.1.1,yn⟩,hy.2⟩ ⟨z,⟨hz.1.1,zn⟩,hz.2⟩
  exact apart ⟨w,⟨ws,nu wn⟩,wv,ww⟩

end Surface.Separation
end
