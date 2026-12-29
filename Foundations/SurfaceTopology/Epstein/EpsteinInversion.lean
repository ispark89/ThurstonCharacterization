/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinNesting
public import Foundations.SurfaceTopology.Epstein.EpsteinBranch
public import Foundations.SurfaceTopology.Epstein.EpsteinFar
public import Foundations.SurfaceTopology.Epstein.EpsteinParallelSide

/-! # Orientation of an essential free homotopy class

A homotopy to the reverse would give a deck transformation reversing the
period along an embedded lift. Its square cannot stabilize the lift, by
the displacement logarithm. The three resulting parallel lines would
then be in the forbidden branching configuration. -/

@[expose] public section
open HyperbolicSurface.Representatives Surface.Bigon Surface.Covering
open Set Function Topology Surface Thurston Filter Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves

/-- A plane involution has a fixed point. The logarithm of the displacement
would otherwise change by a constant on applying the involution. -/
theorem plane_involution_fixed (r : ℂ ≃ₜ ℂ) (inv : ∀ z, r (r z) = z) :
    ∃ z, r z = z := by
  by_contra! no
  let H : C(ℂ,{z : ℂ // z ≠ 0}) := ⟨fun z => ⟨r z-z,sub_ne_zero.mpr (no z)⟩,
    (r.continuous.sub continuous_id).subtype_mk _⟩
  obtain ⟨L,⟨_,eq⟩,_⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts H 0
    (Complex.log (H 0).val) (Subtype.ext (Complex.exp_log (H 0).property))
  have e (z : ℂ) : Complex.exp (L z) = r z-z := congrArg Subtype.val (congrFun eq z)
  let V (z : ℂ) := L (r z) - L z
  have c : Continuous V := (L.continuous.comp r.continuous).sub L.continuous
  have v (z) : Complex.exp (V z) = -1 := by
    unfold V
    rw [Complex.exp_sub,e,e,inv,← neg_sub,neg_div,div_self (sub_ne_zero.mpr (no z))]
  have constant : V = fun _ => V 0 := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq c continuous_const ?_ 0 rfl
    funext y
    exact Subtype.ext ((v y).trans (v 0).symm)
  have a := congrFun constant (r 0)
  change L (r (r 0)) - L (r 0) = L (r 0) - L 0 at a
  rw [inv] at a
  have k : V 0 = 0 := by unfold V; linear_combination -a / 2
  have t := v 0
  rw [k,Complex.exp_zero] at t
  norm_num at t

variable {S : Type} [TopologicalSpace S] [T2Space S] {p : ℂ → S} {f : ℝ → S}
  {u : ℝ → ℂ}

omit [T2Space S] in
private theorem square_off (cov : IsCoveringMap p) (hf : Simple f)
    (hu : IsClosedEmbedding u) (pu : ∀ t, p (u t) = f t)
    (d r : ℂ ≃ₜ ℂ) (od : ∀ z, p (d z) = p z) (ov : ∀ z, p (r z) = p z)
    (step : ∀ t, d (u t) = u (t+1)) (back : ∀ t, d (r (u t)) = r (u (t-1))) :
    Disjoint (range u) (range (r ∘ r ∘ u)) := by
  rcases hf.lift_ranges_equal_or_disjoint cov hu.continuous
      (r.continuous.comp (r.continuous.comp hu.continuous))
      pu (fun t => (ov _).trans ((ov _).trans (pu t))) with eq|dis
  case inr => exact dis
  exfalso
  obtain ⟨s,hs⟩ := eq.symm.subset (mem_range_self (0:ℝ))
  change u s = r (r (u 0)) at hs
  obtain ⟨k,hk⟩ := hf.inj s 0 (by rw [← pu,hs,ov,ov,pu])
  have h : ∀ z, r (r z) = (d^k) z := by
    refine congrFun (cov.eq_of_comp_eq (r.continuous.comp r.continuous) (d^k).continuous
      (funext fun z => (ov _).trans ((ov _).trans (deck_zpow_over d od k z).symm)) (u 0) ?_)
    rw [← hs,hk,deck_zpow_step d step]
  have bs (t : ℝ) : d (r (u (-t))) = r (u (-(t+1))) := by
    rw [back,show -t-1 = -(t+1) by ring]
  have d0 : (d^k) (r (u 0)) = r (u (-(0+k))) := by
    simpa using (deck_zpow_step (u:=fun t => r (u (-t))) d bs k 0)
  have z := h (r (u 0))
  rw [← hs,d0,hk] at z
  have i := hu.injective (r.injective z)
  have k0 : k = 0 := by exact_mod_cast (show (k:ℝ) = 0 by linarith)
  rw [k0,zpow_zero] at h
  obtain ⟨x,hx⟩ := plane_involution_fixed r h
  have idr := deck_eq_id_of_fixed cov r ov hx
  have z := back 0
  rw [idr,idr,step] at z
  linarith [hu.injective z]

variable [SecondCountableTopology S] [ChartedSpace Plane S] [OrientedSurface S]

/-- No change of lift can conjugate the translation along an embedded
essential lift to its inverse. -/
theorem no_reversing_deck (cov : IsCoveringMap p) (hf : Simple f)
    (hu : IsClosedEmbedding u) (pu : ∀ t, p (u t) = f t)
    (d r : ℂ ≃ₜ ℂ) (od : ∀ z, p (d z) = p z) (ov : ∀ z, p (r z) = p z)
    (step : ∀ t, d (u t) = u (t+1)) (back : ∀ t, d (r (u t)) = r (u (t-1))) :
    False := by
  let q := r.trans r
  let v := r ∘ u
  let w := q ∘ u
  have uw : Disjoint (range u) (range w) := square_off cov hf hu pu d r od ov step back
  have uv : Disjoint (range u) (range v) := by
    refine (hf.lift_ranges_equal_or_disjoint cov hu.continuous
      (r.continuous.comp hu.continuous) pu (fun t => (ov _).trans (pu t))).resolve_left ?_
    intro e
    obtain ⟨t,ht⟩ := e.symm.subset (mem_range_self (0:ℝ))
    apply disjoint_left.mp uw _ (mem_range_self (0:ℝ))
    exact e.symm.subset ⟨t,congrArg r ht⟩
  have vw : Disjoint (range v) (range w) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨t,rfl⟩ ⟨s,e⟩
    exact disjoint_left.mp uv (mem_range_self t) ⟨s,r.injective e⟩
  obtain ⟨F,cf,op,zero,neg,pos,a,b⟩ :=
    oriented_coordinate hu (reversal_same_side cov hu d r od ov step back uv)
  have wp := no_nested_lifts cov hf hu pu ov cf op zero neg pos a b uw
  have inv (z) : p (r.symm z) = p z := by simpa using (ov (r.symm z)).symm
  have uw' : Disjoint (range u) (range (r.symm ∘ r.symm ∘ u)) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨s,rfl⟩ ⟨t,h⟩
    exact disjoint_left.mp uw (mem_range_self t) ⟨s,(q.symm_apply_eq.mp h).symm⟩
  have wm := no_nested_lifts cov hf hu pu inv cf op zero neg pos b a uw'
  let H := {z | 0 < F z}
  have side (e : ℂ ≃ₜ ℂ) : IsOpen (e '' H) ∧ IsConnected (e '' H) ∧
      Disjoint (e '' H) (range (e ∘ u)) := by
    refine ⟨e.isOpenMap _ (isOpen_lt continuous_const cf),pos.image e e.continuous.continuousOn,
      disjoint_left.mpr ?_⟩
    rintro _ ⟨x,hx,rfl⟩ ⟨t,h⟩
    exact (show 0 < F x from hx).ne ((zero x).mp ⟨t,e.injective h⟩).symm
  have hv := r.isClosedEmbedding.comp hu
  have hw := q.isClosedEmbedding.comp hu
  have vp : ∀ z ∈ range v, 0 < F z := by rintro _ ⟨s,rfl⟩; exact a s
  refine no_planar_branch hu hv hw uv uw vw cf op zero neg pos vp
    (by rintro _ ⟨s,rfl⟩; exact wp s) ⟨_,(side r).1,(side r).2.1,(side r).2.2,?_,?_⟩ ?_
  · rintro _ ⟨s,rfl⟩
    exact ⟨r.symm (u s),b s,r.apply_symm_apply _⟩
  · rintro _ ⟨s,rfl⟩
    exact ⟨r (u s),a s,rfl⟩
  have flip (z) : d (r (d z)) = r z := by
    refine congrFun (cov.eq_of_comp_eq
      (d.continuous.comp (r.continuous.comp d.continuous)) r.continuous
      (funext fun y => (od _).trans ((ov _).trans ((od _).trans (ov _).symm)))
      (u 0) ?_) z
    simp only [comp_apply,step,back,add_sub_cancel_right]
  have fw (t) : d (w t) = w (t+1) := by
    have e := flip (r (u (t+1)))
    rw [back,add_sub_cancel_right] at e
    exact e
  refine far_rectangle cov hu hv hw uv d od step back fw cf zero vp
    ⟨_,(side q).1,(side q).2.1,(side q).2.2,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact ⟨q.symm (u s),wm s,q.apply_symm_apply _⟩
  · rintro _ ⟨s,rfl⟩
    exact ⟨r.symm (u s),b s,congrArg r (r.apply_symm_apply _)⟩

/-- An essential simple closed curve on an orientable surface is not
freely homotopic, with the given parametrization, to its reverse. -/
theorem no_inversion [ConnectedSpace S] (hf : Simple f) (n : ¬ BoundsDisk (range f)) :
    ¬ Move ∅ f (fun t => f (-t)) := by
  intro m
  obtain ⟨p,cov,onto⟩ := planar_cover_of_essential hf (oriented_bicollar hf) n
  obtain ⟨z,hz⟩ := onto (f 0)
  obtain ⟨u,⟨_,pr⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (⟨f,hf.cont⟩ : C(ℝ,S)) 0 z hz
  have pu (t) : p (u t) = f t := congrFun pr t
  have hu := hf.lift_closed_embedding cov u.continuous pu
    (essential_lifts cov hf n u u.continuous pu)
  obtain ⟨d,od,step⟩ := periodic_lift_deck cov hf.period u.continuous pu
  obtain ⟨v,_,pv,sv⟩ := m.symm.common_deck cov (hf.cont.comp continuous_neg)
    (period_rev hf.period) u.continuous pu d od step
  obtain ⟨r,eq,ov⟩ := universal_deck_at cov
    (show p (u 0) = p (v (-0)) by rw [pu,pv,comp_apply,neg_neg])
  have ev (t : ℝ) : r (u t) = v (-t) := by
    refine congrFun (cov.eq_of_comp_eq (r.continuous.comp u.continuous)
      (v.continuous.comp continuous_neg) (funext fun s => ?_) 0 eq) t
    change p (r (u s)) = p (v (-s))
    rw [ov,pu,pv,comp_apply,neg_neg]
  apply no_reversing_deck cov hf hu pu d r od ov step
  intro t
  rw [ev,sv,ev,show -t + 1 = -(t-1) by ring]

end Surface.Epstein
end

#print axioms Surface.Epstein.no_inversion
