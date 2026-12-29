/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Separation.SphereSchoenflies

@[expose] public section
open Surface.Curves
/-! # Two meetings cut a circle into connected side arcs

Cut the parametrizing circle at a point in the opposite component.
For two parameters in the chosen component there must be a meeting
before both and a meeting after both. An intervening meeting would
then give a third distinct point of the intersection.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Separation
open Pants

variable {C D : Set Y} {p : Y} {f : ℝ → Y}

private theorem contained_in_side {A : Set Y} (ha : IsPreconnected A)
    (dis : A ⊆ Dᶜ) {x : Y} (hx : x ∈ A) (xp : x ∈ side D p) :
    A ⊆ side D p := by
  unfold side
  rw [connectedComponentIn_eq xp]
  exact ha.subset_connectedComponentIn hx dis

private theorem crossing_from_opposite (cf : Continuous f)
    {a b : ℝ} (ab : a ≤ b) (offa : f a ∈ Dᶜ) (offb : f b ∈ Dᶜ)
    (opposite : (f a ∈ side D p ∧ f b ∉ side D p) ∨
      (f b ∈ side D p ∧ f a ∉ side D p)) :
    ∃ s ∈ Ioo a b, f s ∈ D := by
  by_contra! h
  have av : f '' Icc a b ⊆ Dᶜ := by
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.1.eq_or_lt with e|e
    · rwa [← e]
    rcases hs.2.eq_or_lt with d|d
    · rwa [d]
    exact h s ⟨e,d⟩
  have pc := (isPreconnected_Icc (a := a) (b := b)).image f cf.continuousOn
  have left := mem_image_of_mem f (left_mem_Icc.mpr ab)
  have right := mem_image_of_mem f (right_mem_Icc.mpr ab)
  rcases opposite with ⟨u,v⟩|⟨u,v⟩
  · exact v (contained_in_side pc av left u right)
  · exact v (contained_in_side pc av right u left)

private theorem interval_on_one_side (hf : Simple f) (cover : ∀ s, f s ∈ C)
    (fin : (C ∩ D).Finite) (two : (C ∩ D).ncard ≤ 2)
    (off : f 0 ∈ Dᶜ) (opp : f 0 ∉ side D p)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (ab : a ≤ b)
    (ap : f a ∈ side D p) (bp : f b ∈ side D p) :
    f '' Icc a b ⊆ C ∩ side D p := by
  have endp : f 1 = f 0 := by simpa using hf.period 0
  obtain ⟨u,hu,du⟩ := crossing_from_opposite hf.cont ha off (side_sub _ _ ap)
    (Or.inr ⟨ap,opp⟩)
  obtain ⟨v,hv,dv⟩ := crossing_from_opposite hf.cont hb (side_sub _ _ bp)
    (show f 1 ∈ Dᶜ by rwa [endp]) (Or.inl ⟨bp,by rwa [endp]⟩)
  have distinct (s t : ℝ) (h0 : 0 < s) (h1 : t < 1) (st : s < t) : f s ≠ f t := by
    intro eq
    obtain ⟨n,hn⟩ := hf.inj s t eq
    have low : (-1:ℤ) < n := by
      have : (-1:ℝ) < n := by linarith
      exact_mod_cast this
    have high : n < 0 := by
      have : (n:ℝ) < 0 := by linarith
      exact_mod_cast this
    omega
  have dis : f '' Icc a b ⊆ Dᶜ := by
    rintro _ ⟨s,hs,rfl⟩ ds
    have us := hu.2.trans_le hs.1
    have sv := hs.2.trans_lt hv.1
    have size : ({f u,f s,f v} : Set Y).ncard = 3 := ncard_eq_three.mpr
      ⟨_,_,_,distinct _ _ hu.1 (sv.trans hv.2) us,distinct _ _ hu.1 hv.2 (us.trans sv),
        distinct _ _ (hu.1.trans us) hv.2 sv,rfl⟩
    have sub : {f u,f s,f v} ⊆ C ∩ D := by
      rintro _ (rfl|rfl|rfl)
      · exact ⟨cover _,du⟩
      · exact ⟨cover _,ds⟩
      · exact ⟨cover _,dv⟩
    have bound := ncard_le_ncard sub fin
    omega
  exact subset_inter (by rintro _ ⟨s,_,rfl⟩; exact cover _) (contained_in_side
    (isPreconnected_Icc.image f hf.cont.continuousOn) dis
    (mem_image_of_mem f (left_mem_Icc.mpr ab)) ap)

/-- If one circle meets both sides of a second and the two circles
meet in at most two points, then each side cuts a connected arc out
of the first. The assertion allows nonsmooth circles. -/
theorem connected_arc_of_two (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (fin : (C ∩ D).Finite) (two : (C ∩ D).ncard ≤ 2)
    (both : ∀ z ∈ Dᶜ, (C ∩ side D z).Nonempty) (p : Y) (hp : p ∈ Dᶜ) :
    IsPreconnected (C ∩ side D p) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := separation_of_sphere (Homeomorph.refl _) ∅ D hd (disjoint_empty _)
  have other : ∃ q ∈ Dᶜ, q ∉ side D p := by
    by_cases h : x ∈ side D p
    · exact ⟨y,hy,by unfold side; rw [connectedComponentIn_eq h]; exact hxy⟩
    · exact ⟨x,hx,h⟩
  obtain ⟨q,hq,qp⟩ := other
  obtain ⟨z,zc,zq⟩ := both q hq
  have zp : z ∉ side D p := by
    intro h
    apply qp
    rw [← same zq h]
    exact mem_connectedComponentIn hq
  let e := hc.some.symm
  have he := walk_simple e
  have rr := walk_range e
  obtain ⟨t,ht⟩ := (show z ∈ range (walk e) by rwa [rr])
  let g (s : ℝ) := walk e (s+t)
  have hg : Simple g := by
    refine ⟨he.cont.comp (continuous_id.add continuous_const),?_,?_⟩
    · intro s
      unfold g
      rw [add_right_comm,he.period]
    · intro s r eq
      obtain ⟨n,h⟩ := he.inj (s+t) (r+t) eq
      exact ⟨n,by linarith⟩
  have cover (s : ℝ) : g s ∈ C := by rw [← rr]; exact mem_range_self _
  have start : g 0 = z := by simp [g,ht]
  have param (w : Y) (hw : w ∈ C) : ∃ a : I, g a = w := by
    obtain ⟨u,rfl⟩ := (show w ∈ range (walk e) by rwa [rr])
    obtain ⟨a,ha⟩ := covers_I hg.period (u-t)
    exact ⟨a,ha.trans (by simp [g])⟩
  have segment {a b : ℝ} := interval_on_one_side (a := a) (b := b) hg cover fin two
    (show g 0 ∈ Dᶜ by rw [start]; exact side_sub _ _ zq) (show g 0 ∉ side D p by rwa [start])
  obtain ⟨u,hu⟩ := both p hp
  apply isPreconnected_of_forall u
  intro v hv
  obtain ⟨a,rfl⟩ := param u hu.1
  obtain ⟨b,rfl⟩ := param v hv.1
  rcases le_total (a : ℝ) (b : ℝ) with h|h
  · exact ⟨_,segment a.property.1 b.property.2 h hu.2 hv.2,
      mem_image_of_mem _ (left_mem_Icc.mpr h),mem_image_of_mem _ (right_mem_Icc.mpr h),
      isPreconnected_Icc.image _ hg.cont.continuousOn⟩
  · exact ⟨_,segment b.property.1 a.property.2 h hv.2 hu.2,
      mem_image_of_mem _ (right_mem_Icc.mpr h),mem_image_of_mem _ (left_mem_Icc.mpr h),
      isPreconnected_Icc.image _ hg.cont.continuousOn⟩

end Surface.Separation
end
