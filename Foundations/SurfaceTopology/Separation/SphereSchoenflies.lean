/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.MarkFreeBand
public import Schoenflies.JordanSchoenflies

@[expose] public section
open Surface.Curves
/-! # Jordan–Schönflies coordinates with two prescribed poles

Transfer the relative plane theorem of Álvaro Begué to the compactified
complex plane. A homeomorphism of the open side corrects the second pole
without changing the circle.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Separation
open Pants

theorem plane_jordan {C : Set Schoenflies.Plane} (hc : Nonempty (C ≃ₜ Circle)) :
    Schoenflies.IsJordanCurve C := by
  let e := hc.some.symm
  have sf := walk_simple e
  refine ⟨walk e,⟨sf.cont.continuousOn,by simpa using (sf.period 0).symm,?_⟩,?_⟩
  · intro x hx y hy eq
    obtain ⟨n,hn⟩ := sf.inj x y eq
    have l : (-1:ℤ) < n := by
      have : (-1:ℝ) < n := by linarith [hx.1,hy.2]
      exact_mod_cast this
    have r : n < 1 := by
      have : (n:ℝ) < 1 := by linarith [hx.2,hy.1]
      exact_mod_cast this
    have : n = 0 := by omega
    simpa [this] using hn
  · refine Eq.trans ?_ (walk_range e)
    refine Set.Subset.antisymm (image_subset_range _ _) ?_
    rintro _ ⟨t,rfl⟩
    obtain ⟨s,hs⟩ := covers_I sf.period t
    exact ⟨s,s.property,hs⟩

private theorem round_plane {C : Set ℂ} (hc : Nonempty (C ≃ₜ Circle)) :
    ∃ e : ℂ ≃ₜ ℂ, e '' C = Metric.sphere (0:ℂ) 1 := by
  let a : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let B := Metric.sphere (0:ℂ) 1
  let b : B ≃ₜ Circle := Homeomorph.refl _
  let f := ((a.image C).symm.trans hc.some).trans (b.symm.trans (a.image B))
  have sc := plane_jordan (C := a '' C) ⟨(a.image C).symm.trans hc.some⟩
  have sb := plane_jordan (C := a '' B) ⟨(a.image B).symm.trans b⟩
  obtain ⟨u,hu⟩ := Schoenflies.jordan_schoenflies_of_homeomorph sc sb f
  have eq : u '' (a '' C) = a '' B := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩
      rw [show u z = _ from hu ⟨z,hz⟩]
      exact (f _).property
    · intro z hz
      let w := f.symm ⟨z,hz⟩
      exact ⟨w,w.property,(hu w).trans (congrArg Subtype.val (f.apply_symm_apply _))⟩
  refine ⟨(a.trans u).trans a.symm,?_⟩
  change (a.symm ∘ (u ∘ a)) '' C = B
  rw [image_comp,image_comp,eq,a.image_symm,preimage_image_eq _ a.injective]

variable {C : Set Y} {p q : Y}

theorem round_sphere_at (hc : Nonempty (C ≃ₜ Circle)) (hp : p ∈ Cᶜ) :
    ∃ e : Y ≃ₜ Y, e '' C = OnePoint.some '' Metric.sphere (0 : ℂ) 1 ∧ e p = ∞ := by
  obtain ⟨j,_,jp⟩ := send_to_infty p
  let B : Set ℂ := OnePoint.some ⁻¹' (j '' C)
  have eq : OnePoint.some '' B = j '' C := by
    refine Set.Subset.antisymm (image_preimage_subset _ _) ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp
      (show j x ≠ ∞ from fun e => hp (j.injective (e.trans jp.symm) ▸ hx))
    exact ⟨w,show (w : Y) ∈ j '' C by rw [hw]; exact mem_image_of_mem _ hx,hw⟩
  let b : B ≃ₜ (j '' C) := (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage B).trans
    (Homeomorph.setCongr eq)
  obtain ⟨u,hu⟩ := round_plane (C := B) ⟨b.trans ((j.image C).symm.trans hc.some)⟩
  refine ⟨j.trans u.onePointCongr,?_,by rw [Homeomorph.trans_apply,jp]; rfl⟩
  change (u.onePointCongr ∘ j) '' C = _
  rw [image_comp,← eq,← hu,image_image,image_image]
  rfl

theorem round_sphere_circle (hc : Nonempty (C ≃ₜ Circle)) :
    ∃ e : Y ≃ₜ Y, e '' C = OnePoint.some '' Metric.sphere (0 : ℂ) 1 := by
  obtain ⟨p,hp,_⟩ := separation_of_sphere (Homeomorph.refl Y) ∅ C hc (disjoint_empty _)
  obtain ⟨e,he,_⟩ := round_sphere_at hc hp
  exact ⟨e,he⟩

/-- A coordinate sending a prescribed pair on opposite sides to
infinity and zero, respectively. -/
theorem round_sphere_poles (hc : Nonempty (C ≃ₜ Circle)) (hp : p ∈ Cᶜ) (hq : q ∈ Cᶜ)
    (sep : q ∉ side C p) :
    ∃ e : Y ≃ₜ Y, e '' C = OnePoint.some '' Metric.sphere (0 : ℂ) 1 ∧
      e p = ∞ ∧ e q = ((0:ℂ):Y) := by
  obtain ⟨a,ac,ap⟩ := round_sphere_at hc hp
  let W : Set Y := OnePoint.some '' Metric.ball (0:ℂ) 1
  have op : IsOpen W := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have conn : IsPreconnected W :=
    (convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have no : ∞ ∉ W := by rintro ⟨x,_,hx⟩; exact OnePoint.coe_ne_infty _ hx
  have iq : a q ∈ W := by
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp
      (show a q ≠ ∞ from fun eq => sep (by rw [a.injective (eq.trans ap.symm)]; exact mem_connectedComponentIn hp))
    rw [← hz]
    refine ⟨z,?_,rfl⟩
    rw [Metric.mem_ball,dist_zero_right]
    rcases lt_trichotomy ‖z‖ 1 with h|h|h
    · exact h
    · exfalso
      apply hq
      rw [← a.injective.mem_set_image,ac,← hz]
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr h)
    have ni : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
    have inn : z⁻¹ ∈ Metric.ball (0:ℂ) 1 := by
      rw [Metric.mem_ball,dist_zero_right,norm_inv]
      exact inv_lt_one_of_one_lt₀ h
    have mem : (z:Y) ∈ fromNorth '' Metric.ball (0:ℂ) 1 :=
      ⟨z⁻¹,inn,by simp [fromNorth,inv_ne_zero ni]⟩
    have sub : fromNorth '' Metric.ball (0:ℂ) 1 ⊆ (a '' C)ᶜ := by
      rw [ac]
      rintro _ ⟨w,hw,rfl⟩ ⟨v,hv,eq⟩
      by_cases nz : w = 0
      · simp [fromNorth,nz] at eq
      rw [fromNorth,ite_eq_right nz] at eq
      have e := OnePoint.coe_injective eq
      rw [mem_sphere_zero_iff_norm,e,norm_inv] at hv
      rw [Metric.mem_ball,dist_zero_right] at hw
      exact hw.ne (inv_eq_one.mp hv)
    have inf : ∞ ∈ fromNorth '' Metric.ball (0:ℂ) 1 :=
      ⟨0,Metric.mem_ball_self zero_lt_one,by simp [fromNorth]⟩
    have move := ((convex_ball _ _).isPreconnected.image _ continuous_fromNorth.continuousOn
      ).subset_connectedComponentIn inf sub mem
    rw [hz,← ap,← a.image_compl,← a.image_connectedComponentIn hp,a.injective.mem_set_image] at move
    exact (sep move).elim
  obtain ⟨u,fix,eq⟩ := Pants.move op conn iq
    (show ((0:ℂ):Y) ∈ W from ⟨0,Metric.mem_ball_self zero_lt_one,rfl⟩) no
  refine ⟨a.trans u,?_,by rw [Homeomorph.trans_apply,ap,fix _ no],eq⟩
  change (u ∘ a) '' C = _
  rw [image_comp,ac]
  refine (image_congr (g := id) ?_).trans (image_id _)
  rintro _ ⟨z,hz,rfl⟩
  apply fix
  rintro ⟨w,hw,eq⟩
  have := OnePoint.coe_injective eq
  subst w
  exact (Metric.mem_ball.mp hw).ne (Metric.mem_sphere.mp hz)

end Surface.Separation
end
