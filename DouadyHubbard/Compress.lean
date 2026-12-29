/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import DouadyHubbard.Section08
public import Foundations.SurfaceTopology.Annulus.SphereAnnulus
public import Foundations.SurfaceTopology.Covering.Peripheral
public import Foundations.TeichmullerSpaces.FiniteMove
@[expose] public section
open Surface Thurston Thurston.Sphere Set Filter Topology Function
open scoped Manifold OnePoint Thurston.Sphere
noncomputable section
namespace DouadyHubbard.Initial
open SphereQuadratic Surface.Pants Surface.Separation Surface.Annulus Surface.Peripheral
variable {P C W : Set Y} {p q : Y}

theorem squeeze_compact (hc : Nonempty (C ≃ₜ Circle)) (hq : q ∈ Cᶜ)
    (hp : p ∈ Cᶜ) (out : p ∉ side C q) (kw : IsCompact W) (sw : W ⊆ side C q) :
    ∃ z : ℂ, (z:Y) ∈ side C q ∧ ∀ V ∈ 𝓝 (z:Y), ∃ u : Y ≃ₜ Y, Positive u ∧
      (∀ x ∉ side C q, u x = x) ∧ MapsTo u W V := by
  obtain ⟨e,ec,_,ep⟩ := round_sphere_poles hc hp hq
    (fun h => out (by rw [← show side C p = side C q from connectedComponentIn_eq h]; exact mem_connectedComponentIn hp))
  let k : ℂ → Y := e.symm ∘ OnePoint.some
  have ck : Continuous k := e.symm.continuous.comp OnePoint.continuous_coe
  have ok : IsOpenMap k := e.symm.isOpenMap.comp OnePoint.isOpenEmbedding_coe.isOpenMap
  have ik : Injective k := e.symm.injective.comp OnePoint.coe_injective
  have bound : k '' Metric.sphere (0:ℂ) 1 = C := by
    unfold k
    rw [image_comp,← ec,e.image_symm,e.injective.preimage_image]
  let D := k '' Metric.ball (0:ℂ) 1
  have dp : q ∈ D := ⟨0,Metric.mem_ball_self zero_lt_one,e.symm_apply_eq.mpr ep.symm⟩
  have dc : D ⊆ Cᶜ := by
    rw [← bound]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
    obtain rfl := ik eq
    exact (Metric.mem_ball.mp hz).ne (Metric.mem_sphere.mp hw)
  have ds : D ⊆ side C q :=
    ((convex_ball _ _).isPreconnected.image k ck.continuousOn).subset_connectedComponentIn dp dc
  let B := k '' Metric.closedBall (0:ℂ) 1
  have cb : IsClosed B := ((isCompact_closedBall _ _).image ck).isClosed
  have sep : Disjoint D Bᶜ := disjoint_left.mpr fun _ hy =>
    fun h' => h' (image_mono Metric.ball_subset_closedBall hy)
  have sub : side C q ⊆ D ∪ Bᶜ := by
    intro x hx
    by_cases h : x ∈ B
    · left
      obtain ⟨z,hz,rfl⟩ := h
      refine ⟨z,Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hz) ?_),rfl⟩
      intro eq
      apply side_sub q C hx
      rw [← bound]
      exact mem_image_of_mem _ (Metric.mem_sphere.mpr eq)
    · exact Or.inr h
  have sd := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (ok _ Metric.isOpen_ball) cb.isOpen_compl sep sub ⟨q,mem_connectedComponentIn hq,dp⟩
  obtain ⟨z,hz⟩ := OnePoint.denseRange_coe.exists_mem_open (open_side_of_circle hc q)
    ⟨q,mem_connectedComponentIn hq⟩
  obtain ⟨a,af,az⟩ := move (open_side_of_circle hc q) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn hq) hz out
  refine ⟨z,hz,fun V hv => ?_⟩
  have at0 : (a ∘ k) 0 = (z:Y) := by
    change a (e.symm _) = _
    rw [← ep,Homeomorph.symm_apply_apply,az]
  obtain ⟨ε,he,inc⟩ := Metric.mem_nhds_iff.mp ((a.continuous.comp ck).continuousAt.preimage_mem_nhds
    (x := (0:ℂ)) (show V ∈ 𝓝 ((a ∘ k) 0) from at0.symm ▸ hv))
  let L := Metric.closedBall (0:ℂ) 1 ∩ k ⁻¹' W
  have kl : IsCompact L := (isCompact_closedBall _ _).inter_right (kw.isClosed.preimage ck)
  have sm (w) (hw : w ∈ L) : ‖w‖ < 1 := by
    obtain ⟨v,hv,e'⟩ := sd (sw hw.2)
    exact mem_ball_zero_iff.mp (by rwa [← ik e'])
  have bd : ∃ b : ℝ, 0 ≤ b ∧ ∀ w ∈ L, ‖scale 1 b w‖ < ε := by
    rcases L.eq_empty_or_nonempty with h|h
    · exact ⟨0,le_rfl,fun w hw => (show w ∈ (∅ : Set ℂ) from h ▸ hw).elim⟩
    obtain ⟨w,hw,m⟩ := kl.exists_isMaxOn h continuous_norm.continuousOn
    let b := 1 / (ε * (1 - ‖w‖))
    have d := sub_pos.mpr (sm w hw)
    have bp : 0 < b := by unfold b; positivity
    refine ⟨b,bp.le,fun v hv => ?_⟩
    have pos : 0 < 1 + b * 1 := by positivity
    rw [scale_norm pos,div_lt_iff₀ (den_pos pos v)]
    have h : ε * (b * (1 - ‖w‖)) = 1 := by unfold b; field_simp
    apply (sm v hv).trans_le
    calc
      _ = ε * (b * (1 - ‖w‖)) := h.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ((sub_le_sub_left (m hv) _).trans (le_max_right _ _)) bp.le).trans (le_add_of_nonneg_left zero_le_one)) he.le
  obtain ⟨b,bp,bm⟩ := bd
  obtain ⟨u,_,ue⟩ := scale_iso zero_lt_one bp (P := ∅) (by simp)
  let f := e.trans (u.trans (e.symm.trans a))
  have fix (x) (hx : x ∉ side C q) : f x = x := by
    have eq : u (e x) = e x := by
      rw [ue]
      generalize h : e x = y
      induction y using OnePoint.rec with
      | infty => rfl
      | coe t =>
        have lt : 1 ≤ ‖t‖ := le_of_not_gt fun l => hx
          (ds ⟨t,mem_ball_zero_iff.mpr l,e.symm_apply_eq.mpr h.symm⟩)
        exact congrArg OnePoint.some (scale_fix t lt)
    change a (e.symm (u (e x))) = x
    rw [eq,Homeomorph.symm_apply_apply,af x hx]
  obtain ⟨r,hr⟩ := OnePoint.denseRange_coe.exists_mem_open (open_side_of_circle hc p)
    ⟨p,mem_connectedComponentIn hp⟩
  refine ⟨f,Position.positive_of_fixed f r ?_,fix,?_⟩
  · filter_upwards [(open_side_of_circle hc p).mem_nhds hr] with x hx
    exact fix x (fun h => out (by rw [← same hx h]; exact mem_connectedComponentIn hp))
  intro x hx
  obtain ⟨w,hw,rfl⟩ := sd (sw hx)
  have small := bm w ⟨Metric.ball_subset_closedBall hw,hx⟩
  change a (e.symm (u (e (e.symm _)))) ∈ V
  rw [Homeomorph.apply_symm_apply,ue]
  exact inc (mem_ball_zero_iff.mpr small)

end DouadyHubbard.Initial
end
