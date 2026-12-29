/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Intersection.CrossingFiniteness

@[expose] public section
open Surface.Bigon Surface.Curves
/-! # Parity of transverse meetings of Jordan circles

On an interval of the parametrizing line the number of crossings
is even exactly when its two endpoints lie on the same side of the
reference circle. We prove this by splitting the interval away from
the crossings. The one-crossing case uses both-sided accumulation
and the openness of the covering parametrization.
-/
open Set Function Surface Thurston Thurston.Sphere Topology Filter
open scoped OnePoint unitInterval Thurston.Sphere
noncomputable section
namespace Surface.Intersection
open Pants

namespace CrossingParity

variable {D : Set Y} {f : ℝ → Y} {a b : ℝ} {p : Y}

/-- The times of intersection in the open parameter interval. -/
def hits (f : ℝ → Y) (D : Set Y) (a b : ℝ) := Ioo a b ∩ f ⁻¹' D

private theorem same_on_segment (cf : Continuous f) (ab : a ≤ b)
    (safe : ∀ t ∈ Icc a b, f t ∈ Dᶜ) :
    f a ∈ side D p ↔ f b ∈ side D p := by
  have mem : f b ∈ side D (f a) := by
    apply (isPreconnected_Icc.image f cf.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (left_mem_Icc.mpr ab)) _ (mem_image_of_mem f (right_mem_Icc.mpr ab))
    rintro _ ⟨t,ht,rfl⟩
    exact safe t ht
  constructor
  · intro h
    unfold side
    rw [connectedComponentIn_eq h]
    exact mem
  · intro h
    rw [← same mem h]
    exact mem_connectedComponentIn (safe a (left_mem_Icc.mpr ab))

private theorem approach_in_interval (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (cross : CrossesLocally (range f) D) {t : ℝ} (ht : t ∈ hits f D a b)
    (hp : p ∈ Dᶜ) : ∃ s ∈ Ioo a b, f s ∈ side D p := by
  have cl : f t ∈ closure (range f ∩ side D p) :=
    cross.approach ⟨mem_range_self _,ht.2⟩ (circle_subset_closure_side hd hp ht.2)
  have op := hf.cover.isOpenMap (Ioo a b) isOpen_Ioo
  obtain ⟨U,ou,eq⟩ := isOpen_induced_iff.mp op
  have ft : f t ∈ U := by
    change rangeFactorization f t ∈ Subtype.val ⁻¹' U
    rw [eq]
    exact mem_image_of_mem _ ht.1
  obtain ⟨w,wu,wc,wp⟩ := mem_closure_iff.mp cl U ou ft
  have mem : (⟨w,wc⟩ : range f) ∈ rangeFactorization f '' Ioo a b := by
    rw [← eq]
    exact wu
  obtain ⟨s,hs,he⟩ := mem
  have sw : f s = w := congrArg Subtype.val he
  exact ⟨s,hs,sw.symm ▸ wp⟩

private theorem one_crossing (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (cross : CrossesLocally (range f) D)
    (ha : f a ∈ Dᶜ) (hb : f b ∈ Dᶜ)
    (hp : p ∈ Dᶜ) (one : (hits f D a b).ncard = 1) :
    ¬ (f a ∈ side D p ↔ f b ∈ side D p) := by
  obtain ⟨t,eq⟩ := ncard_eq_one.mp one
  have ht : t ∈ hits f D a b := eq.symm ▸ mem_singleton _
  have other : ∃ q ∈ Dᶜ, q ∉ side D p := by
    obtain ⟨x,hx,y,hy,hxy⟩ := separation_of_sphere (Homeomorph.refl _) ∅ D hd (disjoint_empty _)
    by_cases h : x ∈ side D p
    · exact ⟨y,hy,by unfold side; rw [connectedComponentIn_eq h]; exact hxy⟩
    · exact ⟨x,hx,h⟩
  obtain ⟨q,hq,qp⟩ := other
  obtain ⟨u,hu,up⟩ := approach_in_interval hf hd cross ht hp
  obtain ⟨v,hv,vq⟩ := approach_in_interval hf hd cross ht hq
  have vp : f v ∉ side D p := by
    intro h
    apply qp
    rw [← same vq h]
    exact mem_connectedComponentIn hq
  have only (z : ℝ) (hz : z ∈ Icc a b) (dz : f z ∈ D) : z = t := by
    have za : a < z := hz.1.lt_of_ne (fun e => ha (e.symm ▸ dz))
    have zb : z < b := hz.2.lt_of_ne (fun e => hb (e ▸ dz))
    have mem : z ∈ hits f D a b := ⟨⟨za,zb⟩,dz⟩
    rwa [eq,mem_singleton_iff] at mem
  intro sameEnds
  have state (s : ℝ) (hs : s ∈ Ioo a b) (safe : f s ∈ Dᶜ) :
      f a ∈ side D p ↔ f s ∈ side D p := by
    rcases lt_trichotomy s t with h|h|h
    · apply same_on_segment hf.cont hs.1.le
      intro z hz dz
      exact (hz.2.trans_lt h).ne (only z ⟨hz.1,hz.2.trans hs.2.le⟩ dz)
    · exact (safe (h.symm ▸ ht.2)).elim
    · refine sameEnds.trans (same_on_segment hf.cont hs.2.le ?_).symm
      intro z hz dz
      exact (h.trans_le hz.1).ne (only z ⟨hs.1.le.trans hz.1,hz.2⟩ dz).symm
  exact vp ((state v hv (side_sub _ _ vq)).mp ((state u hu (side_sub _ _ up)).mpr up))

/-- Transverse crossings detect the side of the endpoint modulo two. -/
theorem segment_parity (hf : Simple f) (hd : Nonempty (D ≃ₜ Circle))
    (cross : CrossesLocally (range f) D) (hp : p ∈ Dᶜ)
    (ab : a ≤ b) (ha : f a ∈ Dᶜ) (hb : f b ∈ Dᶜ) (fin : (hits f D a b).Finite) :
    Even (hits f D a b).ncard ↔ (f a ∈ side D p ↔ f b ∈ side D p) := by
  suffices step : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → f a ∈ Dᶜ → f b ∈ Dᶜ →
      (hits f D a b).Finite → (hits f D a b).ncard = n →
      (Even n ↔ (f a ∈ side D p ↔ f b ∈ side D p)) from step _ a b ab ha hb fin rfl
  clear ab ha hb fin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b ab ha hb fin num
    rcases lt_trichotomy n 1 with h|h|h
    · have nz : n = 0 := by omega
      have emp := (ncard_eq_zero fin).mp (num.trans nz)
      have safe : ∀ t ∈ Icc a b, f t ∈ Dᶜ := by
        intro t ht
        rcases ht.1.eq_or_lt with e|e
        · rwa [← e]
        rcases ht.2.eq_or_lt with d|d
        · rwa [d]
        intro ht'
        exact (show t ∉ hits f D a b by simp [emp]) ⟨⟨e,d⟩,ht'⟩
      rw [nz]
      exact iff_of_true (by simp) (same_on_segment hf.cont ab safe)
    · rw [h]
      exact iff_of_false (by simp) (one_crossing hf hd cross ha hb hp (num.trans h))
    · obtain ⟨s,t,hs,ht,st⟩ := (one_lt_ncard_iff fin).mp (num.symm ▸ h)
      obtain ⟨u,v,hu,hv,uv⟩ : ∃ u v, u ∈ hits f D a b ∧ v ∈ hits f D a b ∧ u < v := by
        rcases st.lt_or_gt with hst|hst
        · exact ⟨s,t,hs,ht,hst⟩
        · exact ⟨t,s,ht,hs,hst⟩
      obtain ⟨c,hc,nc⟩ := (Ioo_infinite uv).exists_notMem_finite fin
      have ac := hu.1.1.trans hc.1
      have cb := hc.2.trans hv.1.2
      have fc : f c ∈ Dᶜ := fun h => nc ⟨⟨ac,cb⟩,h⟩
      have fl : (hits f D a c).Finite := fin.subset
        (fun _ h => ⟨⟨h.1.1,h.1.2.trans cb⟩,h.2⟩)
      have fr : (hits f D c b).Finite := fin.subset
        (fun _ h => ⟨⟨ac.trans h.1.1,h.1.2⟩,h.2⟩)
      have lp := (ncard_pos fl).mpr ⟨u,⟨hu.1.1,hc.1⟩,hu.2⟩
      have rp := (ncard_pos fr).mpr ⟨v,⟨hc.2,hv.1.2⟩,hv.2⟩
      have dis : Disjoint (hits f D a c) (hits f D c b) :=
        disjoint_left.mpr fun _ l r => l.1.2.not_ge r.1.1.le
      have split : hits f D a b = hits f D a c ∪ hits f D c b := by
        ext w
        constructor
        · intro hw
          rcases lt_trichotomy w c with h|h|h
          · exact Or.inl ⟨⟨hw.1.1,h⟩,hw.2⟩
          · exact (nc (h ▸ hw)).elim
          · exact Or.inr ⟨⟨h,hw.1.2⟩,hw.2⟩
        · rintro (hw|hw)
          · exact ⟨⟨hw.1.1,hw.1.2.trans cb⟩,hw.2⟩
          · exact ⟨⟨ac.trans hw.1.1,hw.1.2⟩,hw.2⟩
      rw [split,ncard_union_eq dis fl fr] at num
      have l := ih _ (show (hits f D a c).ncard < n by omega) a c ac.le ha fc fl rfl
      have r := ih _ (show (hits f D c b).ncard < n by omega) c b cb.le fc hb fr rfl
      rw [← num,Nat.even_add,l,r]
      tauto

end CrossingParity

open CrossingParity

/-- Two transverse Jordan circles on the sphere meet an even number
of times, including the disjoint case. -/
theorem _root_.Surface.Bigon.CrossesLocally.even {C D : Set Y} (cross : CrossesLocally C D)
    (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle)) : Even (C ∩ D).ncard := by
  by_cases empty : C ∩ D = ∅
  · simp [empty]
  obtain ⟨p,hp,_⟩ := separation_of_sphere (Homeomorph.refl _) ∅ D hd (disjoint_empty _)
  obtain ⟨z,hz,zp⟩ := cross.both hd (ne_empty_iff_nonempty.mp empty) p hp
  let e := hc.some.symm
  obtain ⟨t,ht⟩ := (show z ∈ range (walk e) by rw [walk_range]; exact hz)
  let f (u : ℝ) := walk e (u+t)
  have sf : Simple f := by
    have he := walk_simple e
    refine ⟨he.cont.comp (continuous_id.add continuous_const),?_,?_⟩
    · intro s
      unfold f
      rw [add_right_comm,he.period]
    · intro s r eq
      obtain ⟨n,h⟩ := he.inj (s+t) (r+t) eq
      exact ⟨n,by linarith⟩
  have rf : range f = C := by
    rw [← walk_range e]
    refine Subset.antisymm (by rintro _ ⟨s,rfl⟩; exact mem_range_self _) ?_
    rintro _ ⟨s,rfl⟩
    exact ⟨s-t,by simp [f]⟩
  have f0 : f 0 ∈ Dᶜ := by simpa [f,ht] using side_sub _ _ zp
  have f1 : f 1 ∈ Dᶜ := by rw [sf.period.eq]; exact f0
  have img : f '' hits f D 0 1 = C ∩ D := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨rf ▸ mem_range_self _,hs.2⟩
    · rintro w ⟨hw,wd⟩
      obtain ⟨s,rfl⟩ := (show w ∈ range f by rwa [rf])
      obtain ⟨a,ha⟩ := covers_I sf.period s
      have ad : f a ∈ D := ha.symm ▸ wd
      have pos : 0 < (a:ℝ) := a.property.1.lt_of_ne (fun eq => f0 (eq.symm ▸ ad))
      have lt : (a:ℝ) < 1 := a.property.2.lt_of_ne (fun eq => f1 (eq ▸ ad))
      exact ⟨a,⟨⟨pos,lt⟩,ad⟩,ha⟩
  have inj : InjOn f (hits f D 0 1) := by
    intro u hu v hv eq
    obtain ⟨n,hn⟩ := sf.inj u v eq
    have low : (-1:ℤ) < n := by
      have : (-1:ℝ) < n := by linarith [hu.1.1,hv.1.2]
      exact_mod_cast this
    have high : n < 1 := by
      have : (n:ℝ) < 1 := by linarith [hu.1.2,hv.1.1]
      exact_mod_cast this
    have n0 : n = 0 := by omega
    simpa [n0] using hn
  have fin : (hits f D 0 1).Finite := by
    apply Finite.of_finite_image _ inj
    rw [img]
    exact cross.finite (closed_of_circle hc).isCompact (closed_of_circle hd).isCompact
  rw [← img,inj.ncard_image,segment_parity sf hd (rf.symm ▸ cross) hp zero_le_one f0 f1 fin,
    sf.period.eq]

/-- In the transverse case a bound of three meetings reduces to two. -/
theorem _root_.Surface.Bigon.CrossesLocally.le_two_of_le_three {C D : Set Y} (cross : CrossesLocally C D)
    (hc : Nonempty (C ≃ₜ Circle)) (hd : Nonempty (D ≃ₜ Circle))
    (three : (C ∩ D).ncard ≤ 3) : (C ∩ D).ncard ≤ 2 := by
  obtain ⟨k,hk⟩ := cross.even hc hd
  omega

end Surface.Intersection
end
