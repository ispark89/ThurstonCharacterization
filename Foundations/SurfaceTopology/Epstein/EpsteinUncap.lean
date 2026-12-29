/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinComponents
@[expose] public section
open Surface.Annulus Surface.Disk
open Set Function Topology Surface Thurston Metric
open scoped unitInterval
noncomputable section
namespace Surface.Epstein
open Surface.Curves
variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- Concentric circles about an arbitrary interior point, obtained by
affine interpolation with the boundary. -/
def polar (p : UnitDisk) (z : Circle) (r : I) : UnitDisk :=
  ⟨(1-r.val) • p.val + r.val • (z:ℂ),
    (convex_closedBall (0:ℂ) 1) p.property (sphere_subset_closedBall z.property)
      (sub_nonneg.mpr r.property.2) r.property.1 (by ring)⟩

theorem polar_cont (p : UnitDisk) :
    Continuous (fun x : Circle × I => polar p x.1 x.2) := by
  unfold polar; fun_prop

theorem polar_zero (p : UnitDisk) (z : Circle) : polar p z 0 = p := by
  apply Subtype.ext; simp [polar]

theorem polar_one (p : UnitDisk) (z : Circle) : (polar p z 1).val = z.val := by
  simp [polar]

theorem polar_inj {p : UnitDisk} (hp : ‖p.val‖ < 1) (x y : Circle) (r s : I)
    (eq : polar p x r = polar p y s) : r = s ∧ (0 < r.val → x = y) := by
  have a : r.val • (x:ℂ) - s.val • (y:ℂ) = (r.val-s.val) • p.val := by
    have h := congrArg (Subtype.val : UnitDisk → ℂ) eq
    simp only [polar,sub_smul,one_smul] at h
    rw [sub_smul]
    linear_combination (norm := abel) h
  have b := abs_norm_sub_norm_le (r.val • (x:ℂ)) (s.val • (y:ℂ))
  rw [a,norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg r.property.1,
    Real.norm_of_nonneg s.property.1,Circle.norm_coe,Circle.norm_coe,
    mul_one,mul_one,Real.norm_eq_abs] at b
  have e : r = s := by
    by_contra ne
    have h : r.val ≠ s.val := fun h => ne (Subtype.ext h)
    exact (mul_lt_of_lt_one_right (abs_pos.mpr (sub_ne_zero.mpr h)) hp).not_ge b
  subst s
  rw [sub_self,zero_smul,sub_eq_zero] at a
  exact ⟨rfl,fun pos => Subtype.ext ((smul_right_inj pos.ne').mp a)⟩

/-- Trim off a neighborhood of a pole without changing the outer boundary. -/
theorem trim_disk {p : UnitDisk} (hp : ‖p.val‖ < 1)
    (U : Set UnitDisk) (op : IsOpen U) (mem : p ∈ U) :
    ∃ a : C(Circle × I,UnitDisk), Injective a ∧ p ∉ range a ∧
      range (fun z : Circle => a (z,0)) = {x | ‖x.val‖ = 1} ∧ ∀ z, a (z,1) ∈ U := by
  obtain ⟨W,V,_,ov,all,zero,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X:=Circle)) (isCompact_singleton (x:=(0:I)))
    (op.preimage (polar_cont p))
    (by rintro ⟨z,t⟩ ⟨_,ht⟩; change t = 0 at ht; subst t
        change polar p z 0 ∈ U; rwa [polar_zero])
  obtain ⟨δ,pos,sm⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (zero (mem_singleton _)))
  let r : I := ⟨min (δ/2) (1/2),by positivity,by exact (min_le_right _ _).trans (by norm_num)⟩
  have rp : 0 < r.val := by unfold r; dsimp; positivity
  have rt : r.val < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have rv : r ∈ V := by
    apply sm
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |r.val - 0| < δ
    rw [sub_zero,abs_of_pos rp]
    exact (min_le_left _ _).trans_lt (by linarith)
  let R := Icc.convexComb (1:I) r
  have Rpos (t : I) : 0 < (R t).val := by
    rw [show R t = _ from rfl,Icc.coe_convexComb]
    change 0 < (1-t.val)*1 + t.val*r.val
    nlinarith [t.property.2]
  let a : C(Circle × I,UnitDisk) :=
    ⟨fun x => polar p x.1 (R x.2),(polar_cont p).comp
      (continuous_fst.prodMk ((Icc.continuous_convexComb _ _).comp continuous_snd))⟩
  refine ⟨a,?_,?_,?_,?_⟩
  · rintro ⟨x,t⟩ ⟨y,s⟩ h
    obtain ⟨e,z⟩ := polar_inj hp x y (R t) (R s) h
    refine Prod.ext (z (Rpos t)) (Subtype.ext ?_)
    have eq := congrArg Subtype.val e
    simp only [R,Icc.coe_convexComb] at eq
    change (1-t.val)*1 + t.val*r.val = (1-s.val)*1 + s.val*r.val at eq
    apply mul_right_cancel₀ (sub_pos.mpr rt).ne'
    linarith
  · rintro ⟨⟨x,t⟩,h⟩
    have k := (polar_inj hp x x (R t) 0 (h.trans (polar_zero p x).symm)).1
    have b := Rpos t
    rw [k] at b; exact lt_irrefl _ b
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      change ‖(polar p z (R 0)).val‖ = 1
      simp [R,polar_one]
    · intro h
      refine ⟨⟨x.val,by change x.val ∈ sphere (0:ℂ) 1; simpa using (show ‖x.val‖ = 1 from h)⟩,Subtype.ext ?_⟩
      change (polar p _ (R 0)).val = x.val
      rw [show R 0 = 1 from Icc.convexComb_zero _ _]; exact polar_one p _
  · intro z
    change polar p z (R 1) ∈ U
    rw [show R 1 = r from Icc.convexComb_one _ _]
    exact sub (show (z,r) ∈ W ×ˢ V from ⟨all (mem_univ _),rv⟩)

namespace Cut
variable (D : Cut S)

/-- In the one-cap case, return an embedded annulus in the original
surface with its inner boundary in any prescribed neighborhood of the
corresponding collar edge. The annulus avoids the entire closed collar. -/
theorem annulus_near_edge {g : ℝ → S} (out : Disjoint (range D.b) (range g))
    {k : C(UnitDisk,D.caps.Space)} (inj : Injective k)
    (bd : k '' {z | ‖z.val‖ = 1} = range (D.beta out))
    {i : Bool} (one : D.cap i ∈ range k)
    (only : ∀ j, D.cap j ∈ range k → j = i)
    {O : Set S} (op : IsOpen O) (near : ∀ z, (D.edge i z).val ∈ O) :
    ∃ (A : Set S) (e : Circle × I ≃ₜ A), annulusLevel e 0 = range g ∧
      annulusLevel e 1 ⊆ O ∧ Disjoint A (range D.b) := by
  obtain ⟨p,hp⟩ := one
  have sm : ‖p.val‖ < 1 := by
    apply lt_of_le_of_ne (by simpa only [UnitDisk,Metric.mem_closedBall,dist_zero_right] using p.property)
    intro e
    apply D.caps_off_boundary out i
    rw [← bd]; exact ⟨p,e,hp⟩
  let K := (Subtype.val : D.extSet → S) ⁻¹' Oᶜ
  have oc := (D.caps.closed K (op.isClosed_compl.preimage continuous_subtypeVal)).isOpen_compl
  have ev : p ∈ k ⁻¹' (D.caps.q '' K)ᶜ := by
    rintro ⟨x,hx,e⟩
    have no (j : Bool) (z : Circle) (h : D.edge j z = x) : False := by
      have je := only j ⟨p,e.symm.trans ((congrArg D.caps.q h.symm).trans (D.cap_eq j z))⟩
      subst j; exact hx (h ▸ near z)
    rcases (D.caps.eq _ _).mp (e.trans hp) with h|h|h
    · exact no i 1 h.symm
    · obtain ⟨z,hz⟩ := h.1; exact no false z hz
    · obtain ⟨z,hz⟩ := h.1; exact no true z hz
  obtain ⟨a,ai,avoid,edge,last⟩ := trim_disk sm _ (oc.preimage k.continuous) ev
  have away (j : Bool) : D.cap j ∉ range (k.comp a) := by
    rintro ⟨x,h⟩
    have e := only j ⟨a x,h⟩
    subst j; exact avoid ⟨x,inj (h.trans hp.symm)⟩
  obtain ⟨v,hv,un⟩ := D.uncap (k.comp a) away
  let f := Subtype.val ∘ v
  have cf : Continuous f := continuous_subtypeVal.comp v.continuous
  have fi : Injective f := by
    intro x y h
    have e : v x = v y := Subtype.ext h
    exact ai (inj ((hv x).symm.trans ((congrArg D.caps.q e).trans (hv y))))
  refine ⟨range f,(cf.isClosedEmbedding fi).isEmbedding.toHomeomorph,?_,?_,?_⟩
  · change range (fun z : Circle => (v (z,0)).val) = range g
    have eq : range (fun z : Circle => k (a (z,0))) = range (D.beta out) := by
      change range (k ∘ (fun z : Circle => a (z,0))) = _
      rw [range_comp,edge,bd]
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨t,ht⟩ := (show k (a (z,0)) ∈ range (D.beta out) by rw [← eq]; exact ⟨z,rfl⟩)
      exact ⟨t,congrArg Subtype.val (un (z,0) (D.liftOff out t) ht)⟩
    · rintro ⟨t,rfl⟩
      obtain ⟨z,hz⟩ := (show D.beta out t ∈ range (fun z : Circle => k (a (z,0))) by
        rw [eq]; exact mem_range_self _)
      exact ⟨z,congrArg Subtype.val (un (z,0) (D.liftOff out t) hz.symm).symm⟩
  · rintro _ ⟨z,rfl⟩
    change (v (z,1)).val ∈ O
    by_contra h
    exact last z ⟨v (z,1),h,hv _⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨⟨z,t⟩,e⟩
    have hit : D.b (z,t) ∈ D.extSet := by rw [show D.b (z,t) = (v x).val from e]; exact (v x).property
    have no (j : Bool) (h : D.edge j z = v x) : False :=
      away j ⟨x,(hv x).symm.trans ((congrArg D.caps.q h.symm).trans (D.cap_eq _ _))⟩
    rcases (D.at_end z t).mp hit with h|h
    · subst t; exact no false (Subtype.ext e)
    · subst t; exact no true (Subtype.ext e)
end Cut
end Surface.Epstein
end
open Surface.Epstein
#print axioms trim_disk
#print axioms Cut.annulus_near_edge
