/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Gardiner.ThinCollarRelativeLimit

@[expose] public section
open Set Filter Topology Surface Surface.Isotopy
open scoped unitInterval
noncomputable section

/-! # Transport of a relative marking by small point motions

One point is added at a time. The point follows the given isotopy, so
the resulting representative retains the point-pushing class. -/
namespace Surface.Isotopy
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]

/-- Every compact-open neighborhood of the identity contains all
homeomorphisms supported in a sufficiently small neighborhood of x. -/
theorem small_support_mem [T2Space X] (x : X) {V : Set C(X,X)}
    (hv : V ∈ 𝓝 (Homeomorph.refl X).toContinuousMap) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ g : X ≃ₜ X, (∀ z ∉ W, g z = z) →
      g.toContinuousMap ∈ V := by
  obtain ⟨T,tf,ht,inc⟩ := ContinuousMap.mem_nhds_iff.mp hv
  let := tf.fintype
  -- A support meeting K must be entirely inside its prescribed target U.
  have ev : ∀ᶠ z in 𝓝 x, ∀ j : T, x ∈ j.val.1 → z ∈ j.val.2 := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨_,uo,ku⟩ := ht _ _ j.property
    by_cases hx : x ∈ j.val.1
    · exact (uo.eventually_mem (show x ∈ j.val.2 from ku hx)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hx h).elim
  have ev' : ∀ᶠ z in 𝓝 x, ∀ j : T, z ∈ j.val.1 → x ∈ j.val.1 := by
    refine eventually_all.mpr fun j => ?_
    by_cases hx : x ∈ j.val.1
    · exact Eventually.of_forall fun _ _ => hx
    · exact ((ht _ _ j.property).1.isClosed.isOpen_compl.eventually_mem hx).mono
        fun _ h k => (h k).elim
  obtain ⟨W,sub,op,xw⟩ := mem_nhds_iff.mp (ev.and ev')
  refine ⟨W,op,xw,fun g off => inc ?_⟩
  intro K U h z hz
  change g z ∈ U
  by_cases zw : z ∈ W
  · have gz : g z ∈ W := by
      by_contra hn
      exact hn ((g.injective (off _ hn)).symm ▸ zw)
    exact (sub gz).1 ⟨(K,U),h⟩ ((sub zw).2 ⟨(K,U),h⟩ hz)
  · rw [off z zw]
    exact (ht K U h).2.2 hz

/-- Subgroups of homeomorphisms with arbitrarily localized point motions. -/
structure LocalMotions (G : (X ≃ₜ X) → Prop) : Prop where
  identity : G (Homeomorph.refl X)
  comp : ∀ {g h}, G g → G h → G (g.trans h)
  inv : ∀ {g}, G g → G g.symm
  move : ∀ {x : X} {U : Set X}, IsOpen U → x ∈ U →
    ∀ᶠ y in 𝓝 x, ∃ g : X ≃ₜ X, G g ∧ (∀ z ∉ U, g z = z) ∧ g x = y

namespace LocalMotions
variable {G : (X ≃ₜ X) → Prop} {Q : Set S}

/-- This relation records the relative isotopy, including the track of
the new marked point. -/
def Transport (G : (X ≃ₜ X) → Prop) (Q : Set S) (a b : S ≃ₜ X) : Prop :=
  ∃ g : X ≃ₜ X, G g ∧ SurfaceIsotopicRel (a.trans g).toContinuousMap b.toContinuousMap Q

theorem trans (m : LocalMotions G) {a b c : S ≃ₜ X}
    (p : Transport G Q a b) (q : Transport G Q b c) : Transport G Q a c := by
  obtain ⟨g,hg,h⟩ := p
  obtain ⟨k,hk,r⟩ := q
  exact ⟨g.trans k,m.comp hg hk,(h.postcomp k).trans r⟩

theorem symm (m : LocalMotions G) {a b : S ≃ₜ X}
    (p : Transport G Q a b) : Transport G Q b a := by
  obtain ⟨g,hg,h⟩ := p
  have r := h.postcomp g.symm
  rw [show g.symm.toContinuousMap.comp (a.trans g).toContinuousMap = a.toContinuousMap
    from ContinuousMap.ext (fun x => g.symm_apply_apply (a x))] at r
  obtain ⟨H,hH⟩ := r
  exact ⟨g.symm,m.inv hg,H.symm,fun t => hH (unitInterval.symm t)⟩

variable [T2Space X] [CompactSpace X]

/-- Near one time slice, move the new point inside a tiny disk avoiding
the old points. Small support makes the discrepancy isotopic to the
identity relative to the enlarged set. -/
theorem nearby (m : LocalMotions G) {x : S} (hx : x ∉ Q) (fin : Q.Finite)
    (st : IdentityIsotopyNeighborhood S (insert x Q))
    (a : I → S ≃ₜ X) (ca : Continuous fun t => (a t).toContinuousMap)
    (fix : ∀ t s, ∀ z ∈ Q, a t z = a s z) (t : I) :
    ∀ᶠ s in 𝓝 t, Transport G (insert x Q) (a s) (a t) := by
  obtain ⟨U,hu,stable⟩ := st
  let F (p : C(X,X) × I) := (a t).symm.toContinuousMap.comp
    (p.1.comp (a p.2).toContinuousMap)
  have cf : Continuous F := (ContinuousMap.continuous_postcomp _).comp
    (continuous_fst.compCM (ca.comp continuous_snd))
  have base : F ((Homeomorph.refl X).toContinuousMap,t) =
      (Homeomorph.refl S).toContinuousMap := ContinuousMap.ext fun z => (a t).symm_apply_apply z
  obtain ⟨V,hv,T,ht,sub⟩ := mem_nhds_prod_iff.mp
    (cf.continuousAt.preimage_mem_nhds (base.symm ▸ hu :
      U ∈ 𝓝 (F ((Homeomorph.refl X).toContinuousMap,t))))
  obtain ⟨W,wo,xw,small⟩ := small_support_mem (a t x) hv
  have ne : a t x ∉ a t '' Q := fun ⟨z,hz,e⟩ => hx ((a t).injective e ▸ hz)
  have c : Continuous (fun s => a s x) := (show Continuous (fun f : C(S,X) => f x) from continuous_eval_const x).comp ca
  have move := m.move (wo.inter (fin.image (a t)).isClosed.isOpen_compl) ⟨xw,ne⟩
  filter_upwards [ht,c.continuousAt.eventually move] with s hs hs'
  obtain ⟨g,hg,off,gx⟩ := hs'
  have gi (z : X) (hz : z ∉ W) : g.symm z = z :=
    g.symm_apply_eq.mpr (off z (fun k => hz k.1)).symm
  let b := ((a s).trans g.symm).trans (a t).symm
  have close : b.toContinuousMap ∈ U := sub (a := (g.symm.toContinuousMap,s)) ⟨small _ gi,hs⟩
  have rel : ∀ z ∈ insert x Q, b z = z := by
    intro z hz
    change (a t).symm (g.symm (a s z)) = z
    apply (a t).symm_apply_eq.mpr
    apply g.symm_apply_eq.mpr
    rcases hz with rfl | hz
    · exact gx.symm
    · exact (fix s t z hz).trans (off _ (fun h => h.2 (mem_image_of_mem _ hz))).symm
  have r := (stable b close rel).postcomp (a t)
  rw [show (a t).toContinuousMap.comp b.toContinuousMap =
      ((a s).trans g.symm).toContinuousMap from
        ContinuousMap.ext fun z => (a t).apply_symm_apply (g.symm (a s z))] at r
  exact ⟨g.symm,m.inv hg,r⟩

theorem insert_point (m : LocalMotions G) {x : S} (hx : x ∉ Q) (fin : Q.Finite)
    (st : IdentityIsotopyNeighborhood S (insert x Q)) {u v : S ≃ₜ X}
    (iso : SurfaceIsotopicRel u.toContinuousMap v.toContinuousMap Q) :
    Transport G (insert x Q) u v := by
  obtain ⟨H,hH⟩ := iso
  let a (t : I) := (hH t).homeomorph _
  have ca : Continuous (fun t => (a t).toContinuousMap) :=
    H.toContinuousMap.curry.continuous
  have fix : ∀ t s, ∀ z ∈ Q, a t z = a s z :=
    fun t s _ hz => (H.eq_fst t hz).trans (H.eq_fst s hz).symm
  rw [← show a 0 = u from Homeomorph.ext H.apply_zero,
    ← show a 1 = v from Homeomorph.ext H.apply_one]
  refine isPreconnected_univ.induction₂'
    (fun t s => Transport G (insert x Q) (a t) (a s)) ?_
    (fun _ _ _ _ _ _ p q => m.trans p q) (mem_univ 0) (mem_univ 1)
  intro t _
  filter_upwards [(m.nearby hx fin st a ca fix t).filter_mono nhdsWithin_le_nhds] with s h
  exact ⟨m.symm h,h⟩

/-- Restore any finite number of marked points in a prescribed unmarked
isotopy. No differentiability of the isotopy parameter is required. -/
theorem finite_marking (m : LocalMotions G)
    (st : ∀ R : Set S, R.Finite → IdentityIsotopyNeighborhood S R)
    {u v : S ≃ₜ X} (iso : SurfaceIsotopicRel u.toContinuousMap v.toContinuousMap ∅)
    (fin : Q.Finite) : Transport G Q u v := by
  classical
  induction Q, fin using Set.Finite.induction_on with
  | empty => exact ⟨_,m.identity,iso⟩
  | @insert x R hx fr ih =>
    obtain ⟨g,hg,r⟩ := ih
    obtain ⟨k,hk,p⟩ := m.insert_point hx fr (st _ (fr.insert x)) r
    exact ⟨g.trans k,m.comp hg hk,p⟩
end LocalMotions
end Surface.Isotopy
end
