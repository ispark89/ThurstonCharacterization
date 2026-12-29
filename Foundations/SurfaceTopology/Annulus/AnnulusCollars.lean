/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.AnnulusConstruction
public import Foundations.SurfaceTopology.Annulus.MarkFreeBand

@[expose] public section
open HyperbolicSurface.Representatives Surface.Curves
/-! # External collars and the isotopy of boundary circles

An unmarked annulus may end exactly at the curves to be compared.
We attach an external collar on each side in turn, making the original
boundary an interior level. The two isotopies meet at the same central
circle of the original annulus. A sphere coordinate rounding a circle
supplies its bicollar by radial scaling.
-/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped unitInterval OnePoint
noncomputable section
namespace Surface.Annulus
variable {S : Type} [TopologicalSpace S] [T2Space S] {A P : Set S}

/-- The external collar follows the boundary parametrization exactly
and its entire positive part misses the original annulus. -/
def OutsideCollar (P : Set S) (e : Circle × I ≃ₜ A) : Prop :=
  ∃ c : ContinuousMap (Circle × I) S, Injective c ∧ Disjoint (range c) P ∧
    (∀ z, c (z,0) = (e (z,0)).val) ∧ ∀ z t, t ≠ 0 → c (z,t) ∉ A

/-- A bicollar with the named curve as its central circle. -/
def Bicollar (C : Set S) : Prop :=
  ∃ f : ContinuousMap (Circle × ℝ) S, Injective f ∧ range (fun z => f (z,0)) = C

private def midI : I := ⟨1/2,by norm_num,by norm_num⟩
private def nextI : I := ⟨3/4,by norm_num,by norm_num⟩

/-- An unmarked exterior collar suffices to slide the boundary to the
central circle. The doubled parametrization is obtained by gluing along
the common zero slice. -/
private theorem slide_to_middle (sphere : S ≃ₜ Y) (e : Circle × I ≃ₜ A)
    (dis : Disjoint A P) (collar : OutsideCollar P e) :
    CurveIsotopic P (annulusLevel e 0) (annulusLevel e midI) := by
  let := sphere.symm.compactSpace
  obtain ⟨c,ci,cd,c0,out⟩ := collar
  let a : ContinuousMap Circle S :=
    ⟨fun z => c (z,1), c.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let b : ContinuousMap Circle S :=
    ⟨fun z => (e (z,0)).val,continuous_subtypeVal.comp
      (e.continuous.comp (continuous_id.prodMk continuous_const))⟩
  let d : ContinuousMap Circle S :=
    ⟨fun z => (e (z,1)).val,continuous_subtypeVal.comp
      (e.continuous.comp (continuous_id.prodMk continuous_const))⟩
  let L : ContinuousMap.Homotopy a b :=
    { toFun := fun w => c (w.2,σ w.1)
      continuous_toFun := c.continuous.comp (continuous_snd.prodMk
        (unitInterval.continuous_symm.comp continuous_fst))
      map_zero_left := fun z => congrArg (fun t => c (z,t)) unitInterval.symm_zero
      map_one_left := fun z => (congrArg (fun t => c (z,t)) unitInterval.symm_one).trans (c0 z) }
  let R : ContinuousMap.Homotopy b d :=
    { toFun := fun w => (e (w.2,w.1)).val
      continuous_toFun := continuous_subtypeVal.comp (e.continuous.comp continuous_swap)
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let F : Circle × I → S := fun w => (L.trans R) (w.2,w.1)
  have cf : Continuous F := (L.trans R).continuous.comp continuous_swap
  have spec (z : Circle) (t : I) :
      (∃ s : I, s.val = 1 - 2*t.val ∧ t.val ≤ 1/2 ∧ F (z,t) = c (z,s)) ∨
      (∃ s : I, s.val = 2*t.val - 1 ∧ 1/2 < t.val ∧ F (z,t) = (e (z,s)).val) := by
    unfold F
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · left
      refine ⟨σ (⟨2*t.val,by constructor <;> linarith [t.property.1]⟩ : I),rfl,h,rfl⟩
    · right
      exact ⟨⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩,rfl,lt_of_not_ge h,rfl⟩
  have cross {z w : Circle} {s r : I} (eq : c (z,s) = (e (w,r)).val) :
      s = 0 ∧ r = 0 := by
    have hs : s = 0 := by
      by_contra ne
      exact out z s ne (eq.symm ▸ (e (w,r)).property)
    rw [hs,c0] at eq
    exact ⟨hs, (congrArg Prod.snd (e.injective (Subtype.ext eq))).symm⟩
  have inj : Injective F := by
    rintro ⟨z,t⟩ ⟨w,u⟩ eq
    rcases spec z t with ⟨s,hs,ht,he⟩|⟨s,hs,ht,he⟩ <;>
      rcases spec w u with ⟨r,hr,hu,hf⟩|⟨r,hr,hu,hf⟩ <;> rw [he,hf] at eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ci eq)
      exact Prod.ext rfl (Subtype.ext (by change t.val = u.val; linarith))
    · have k := (cross eq).2
      rw [k] at hr
      change 0 = _ at hr
      linarith
    · have k := (cross eq.symm).2
      rw [k] at hs
      change 0 = _ at hs
      linarith
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.injective (Subtype.ext eq))
      exact Prod.ext rfl (Subtype.ext (by change t.val = u.val; linarith))
  have clear : Disjoint (range F) P := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨z,t⟩,rfl⟩
    rcases spec z t with ⟨s,_,_,h⟩|⟨s,_,_,h⟩
    · exact disjoint_left.mp cd ⟨_,h.symm⟩
    · exact disjoint_left.mp dis (h.symm ▸ (e _).property)
  let E := (cf.isClosedEmbedding inj).isEmbedding.toHomeomorph
  have hmid : annulusLevel E midI = annulusLevel e 0 := by
    apply congrArg Set.range
    funext z
    change F (z,midI) = _
    rcases spec z midI with ⟨s,hs,_,h⟩|⟨_,_,ht,_⟩
    · rw [h, show s = 0 from by norm_num [midI] at hs; exact hs, c0]
    · norm_num [midI] at ht
  have hnext : annulusLevel E nextI = annulusLevel e midI := by
    apply congrArg Set.range
    funext z
    change F (z,nextI) = _
    rcases spec z nextI with ⟨_,_,ht,_⟩|⟨s,hs,_,h⟩
    · norm_num [nextI] at ht
    · rw [h,show s = midI from Subtype.ext (by norm_num [midI,nextI] at hs ⊢; exact hs)]
  rw [← hmid,← hnext]
  exact annulus_level_isotopic E clear (sphere_annulus_frontier sphere E) midI nextI
    (by norm_num [midI]) (by norm_num [midI]) (by norm_num [nextI]) (by norm_num [nextI])

omit [T2Space S] in
private theorem positive_band {f : Circle × I → S} (cf : Continuous f) :
    IsPreconnected (f '' (univ ×ˢ Ioi (0:I))) :=
  (isPreconnected_univ.prod isPreconnected_Ioi).image f cf.continuousOn

private theorem external_side (sphere : S ≃ₜ Y) (e : Circle × I ≃ₜ A) :
    ∃ p : S, Disjoint (connectedComponentIn (annulusLevel e 0)ᶜ p) A ∧
      (closure (connectedComponentIn (annulusLevel e 0)ᶜ p) ∩ annulusLevel e 0).Nonempty := by
  let := sphere.symm.surjective.connectedSpace sphere.symm.continuous
  let _ : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace ℂ Y
  let := sphere.locallyConnectedSpace
  let f : Circle × I → S := fun w => (e w).val
  have cf : Continuous f := continuous_subtypeVal.comp e.continuous
  have fi : Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let C := annulusLevel e 0
  have hc : Nonempty (C ≃ₜ Circle) := by
    have c0 : Continuous (fun z => f (z,0)) := cf.comp (continuous_id.prodMk continuous_const)
    have i0 : Injective (fun z => f (z,0)) := fun _ _ h => congrArg Prod.fst (fi h)
    exact ⟨(c0.isClosedEmbedding i0).isEmbedding.toHomeomorph.symm⟩
  have cl : IsClosed C := (isCompact_iff_compactSpace.mpr hc.some.symm.compactSpace).isClosed
  have band : IsPreconnected (A \ C) := by
    have eq : A \ C = f '' (univ ×ˢ Ioi (0:I)) := by
      ext x
      constructor
      · rintro ⟨hx,no⟩
        obtain ⟨⟨z,t⟩,eq⟩ := e.surjective ⟨x,hx⟩
        refine ⟨(z,t),⟨trivial,lt_of_le_of_ne (show (0:I) ≤ t from unitInterval.nonneg t) ?_⟩,
          congrArg Subtype.val eq⟩
        rintro h
        exact no ⟨z,by rw [show (0:I) = t from Subtype.ext h]; exact congrArg Subtype.val eq⟩
      · rintro ⟨⟨z,t⟩,⟨_,ht⟩,rfl⟩
        refine ⟨(e _).property,?_⟩
        rintro ⟨w,h⟩
        exact (show 0 < t from ht).ne (congrArg Prod.snd (fi h))
    rw [eq]
    exact positive_band cf
  obtain ⟨a,ha,b,hb,sep⟩ := separation_of_sphere sphere ∅ C hc (disjoint_empty C)
  have some_side : ∃ p ∈ Cᶜ, Disjoint (connectedComponentIn Cᶜ p) A := by
    by_cases h : Disjoint (connectedComponentIn Cᶜ a) A
    · exact ⟨a,ha,h⟩
    obtain ⟨x,hx,ax⟩ := Set.not_disjoint_iff.mp h
    refine ⟨b,hb,Set.disjoint_left.mpr ?_⟩
    intro y hy ay
    have yx := band.subset_connectedComponentIn (F := Cᶜ)
      ⟨ax, connectedComponentIn_subset _ _ hx⟩ (fun _ h => h.2)
      (show y ∈ A \ C from ⟨ay, connectedComponentIn_subset _ _ hy⟩)
    apply sep
    rw [connectedComponentIn_eq hx,connectedComponentIn_eq yx,← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hb
  obtain ⟨p,hp,avoid⟩ := some_side
  refine ⟨p,avoid,?_⟩
  by_contra no
  let U := connectedComponentIn Cᶜ p
  have sub : closure U ⊆ Cᶜ := fun x hx h => no ⟨x,hx,h⟩
  have incl : closure U ⊆ U := isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hp)) sub
  have c : IsClopen U := ⟨isClosed_of_closure_subset incl,cl.isOpen_compl.connectedComponentIn⟩
  have hu : U = univ := c.eq_univ ⟨p,mem_connectedComponentIn hp⟩
  exact disjoint_left.mp avoid (show f (1,0) ∈ U by rw [hu]; trivial) (e _).property

private theorem adapted_bicollar (e : Circle × I ≃ₜ A)
    (b : Bicollar (annulusLevel e 0)) :
    ∃ F : ContinuousMap (Circle × ℝ) S, Injective F ∧
      ∀ z, F (z,0) = (e (z,0)).val := by
  obtain ⟨g,gi,center⟩ := b
  let g₀ (z : Circle) := g (z,0)
  have cg₀ : Continuous g₀ := g.continuous.comp (continuous_id.prodMk continuous_const)
  have ig₀ : Injective g₀ := fun _ _ h => congrArg Prod.fst (gi h)
  let h := (cg₀.isClosedEmbedding ig₀).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr center)
  let c (z : Circle) : annulusLevel e 0 := ⟨(e (z,0)).val,⟨z,rfl⟩⟩
  have cc : Continuous c := (continuous_subtypeVal.comp
    (e.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _
  have ic : Injective c := by
    intro z w eq
    have eq' : e (z,0) = e (w,0) := Subtype.ext (congrArg (fun u : annulusLevel e 0 => u.val) eq)
    exact congrArg Prod.fst (e.injective eq')
  let k : Circle → Circle := h.symm ∘ c
  have ck : Continuous k := h.symm.continuous.comp cc
  have ik : Injective k := h.symm.injective.comp ic
  refine ⟨⟨fun w => g (k w.1,w.2), g.continuous.comp
    ((ck.comp continuous_fst).prodMk continuous_snd)⟩,?_,?_⟩
  · intro x y eq
    obtain ⟨a,b'⟩ := Prod.mk.inj (gi eq)
    exact Prod.ext (ik a) b'
  · intro z
    exact congrArg Subtype.val (h.apply_symm_apply (c z))

/-- The positive or negative side of a bicollar supplies an exterior
collar. Compactness allows the width to be reduced uniformly to avoid a
closed set of marks. -/
theorem outside_collar_of_bicollar (sphere : S ≃ₜ Y) (e : Circle × I ≃ₜ A)
    (closed : IsClosed P) (dis : Disjoint A P) (b : Bicollar (annulusLevel e 0)) :
    OutsideCollar P e := by
  obtain ⟨F,inj,zero⟩ := adapted_bicollar e b
  obtain ⟨u,v,_,ov,hu,hv,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0:ℝ)))
    (closed.isOpen_compl.preimage F.continuous)
    (by
      rintro ⟨z,t⟩ ⟨_,ht⟩
      change t = 0 at ht
      change F (z,t) ∉ P
      rw [ht,zero]
      exact disjoint_left.mp dis (e _).property)
  obtain ⟨δ,pos,bound⟩ := Metric.isOpen_iff.mp ov 0 (hv (mem_singleton _))
  let l (s : I) : ℝ := δ * (s.val - 1/2)
  let G : Circle × I → S := fun w => F (w.1,l w.2)
  have cg : Continuous G := F.continuous.comp (continuous_fst.prodMk (by unfold l;fun_prop))
  have ig : Injective G := by
    intro x y eq
    obtain ⟨hz,ht⟩ := Prod.mk.inj (inj eq)
    change δ * (x.2.val - 1/2) = δ * (y.2.val - 1/2) at ht
    have h := mul_left_cancel₀ pos.ne' ht
    exact Prod.ext hz (Subtype.ext (by linarith))
  let E := (cg.isClosedEmbedding ig).isEmbedding.toHomeomorph
  obtain ⟨p,far,y,hy,z,hz⟩ := external_side sphere e
  have hy' : y ∈ interior (range G) := by
    have equality : G (z,midI) = y := by
      change F (z,l midI) = _
      rw [show l midI = 0 by norm_num [l,midI],zero]
      exact hz
    rw [← equality]
    by_contra bad
    have fr : (E (z,midI)).val ∈ frontier (range G) :=
      ⟨subset_closure (mem_range_self _),bad⟩
    have r := sphere_annulus_frontier sphere E (E (z,midI)) fr
    rw [E.symm_apply_apply] at r
    rcases r with h|h <;> have h' := congrArg Subtype.val h <;> norm_num [midI] at h'
  obtain ⟨w,hw,other⟩ := mem_closure_iff.mp hy _ isOpen_interior hy'
  obtain ⟨⟨a,t⟩,eq⟩ := interior_subset hw
  have hother : F (a,l t) ∈ connectedComponentIn (annulusLevel e 0)ᶜ p :=
    by change G (a,t) ∈ _; rwa [eq]
  have lt0 : l t ≠ 0 := by
    intro h
    rw [h,zero] at hother
    exact disjoint_left.mp far hother (e _).property
  let c : ContinuousMap (Circle × I) S := ⟨fun w => F (w.1,l t * w.2.val),
    F.continuous.comp (continuous_fst.prodMk
      (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)))⟩
  have ci : Injective c := by
    intro x y h
    obtain ⟨r,s⟩ := Prod.mk.inj (inj h)
    exact Prod.ext r (Subtype.ext (mul_left_cancel₀ lt0 s))
  have c0 (z : Circle) : c (z,0) = (e (z,0)).val := by
    change F (z,l t * 0) = _
    rw [mul_zero,zero]
  refine ⟨c,ci,?_,c0,?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨⟨b,s⟩,rfl⟩
    apply sub (a := (b,l t * s.val))
    refine ⟨hu trivial,bound ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg s.property.1]
    have ab : |l t| < δ := by
      rw [show l t = δ * (t.val - 1/2) from rfl,abs_mul,abs_of_pos pos]
      exact (mul_lt_of_lt_one_right pos (abs_lt.mpr
        ⟨by linarith [t.property.1],by linarith [t.property.2]⟩))
    exact (mul_le_of_le_one_right (abs_nonneg _) s.property.2).trans_lt ab
  · intro z s hs
    let T := c '' (univ ×ˢ Ioi (0:I))
    have co : IsPreconnected T := positive_band c.continuous
    have hit : F (a,l t) ∈ T := by
      refine ⟨(a,1),⟨trivial,zero_lt_one⟩,?_⟩
      change F (a,l t * 1) = _
      rw [mul_one]
    have avoid : T ⊆ (annulusLevel e 0)ᶜ := by
      rintro _ ⟨⟨w,q⟩,⟨_,hq⟩,rfl⟩ ⟨z,h⟩
      exact (show 0 < q from hq).ne (congrArg Prod.snd (ci ((c0 z).trans h)))
    apply disjoint_left.mp far
    rw [connectedComponentIn_eq hother]
    exact co.subset_connectedComponentIn hit avoid
      ⟨(z,s),⟨trivial,lt_of_le_of_ne (unitInterval.nonneg s) (fun h => hs (Subtype.ext h.symm))⟩,rfl⟩


/-- An annulus bounded by bicollared curves gives a relative ambient
isotopy of the boundary curves, without any parameters extending past
the ends in the original annulus. -/
theorem sphere_annulus_ends_isotopic (sphere : S ≃ₜ Y)
    (e : Circle × I ≃ₜ A) (closed : IsClosed P) (dis : Disjoint A P)
    (left : Bicollar (annulusLevel e 0)) (right : Bicollar (annulusLevel e 1)) :
    CurveIsotopic P (annulusLevel e 0) (annulusLevel e 1) := by
  let f := ((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph).trans e
  have rev (t : I) : annulusLevel f t = annulusLevel e (σ t) := rfl
  have ini : annulusLevel f 0 = annulusLevel e 1 := by rw [rev,unitInterval.symm_zero]
  have mid : annulusLevel f midI = annulusLevel e midI := by
    rw [rev,show σ midI = midI from Subtype.ext (by norm_num [midI])]
  have h := slide_to_middle sphere e dis (outside_collar_of_bicollar sphere e closed dis left)
  have k := slide_to_middle sphere f dis (outside_collar_of_bicollar sphere f closed dis
    (ini.symm ▸ right))
  rw [ini,mid] at k
  exact h.trans k.symm

omit [T2Space S] in
/-- Pull back the radial bicollar of a round sphere circle. -/
theorem bicollar_of_round {C : Set S} (r : S ≃ₜ Y)
    (circle : r '' C = OnePoint.some '' Metric.sphere (0 : ℂ) 1) :
    Bicollar C := by
  let G : Circle × ℝ → ℂ := fun w => Real.exp w.2 • (w.1 : ℂ)
  have cont : Continuous G := (Real.continuous_exp.comp continuous_snd).smul
    (continuous_subtypeVal.comp continuous_fst)
  have norm (w : Circle × ℝ) : ‖G w‖ = Real.exp w.2 := by
    rw [show G w = _ from rfl, norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
      Circle.norm_coe,mul_one]
  have inj : Injective G := by
    rintro ⟨a,t⟩ ⟨b,s⟩ h
    have ht : t = s := Real.exp_injective ((norm (a,t)).symm.trans
      ((congrArg Norm.norm h).trans (norm (b,s))))
    subst s
    have hab : (a : ℂ) = (b : ℂ) := (smul_right_inj (Real.exp_pos t).ne').mp h
    exact Prod.ext (Subtype.ext hab) rfl
  let F : ContinuousMap (Circle × ℝ) S := ⟨fun w => r.symm (G w),
    r.symm.continuous.comp (OnePoint.continuous_coe.comp cont)⟩
  have zero (z : Circle) : r (F (z,0)) = ((z:ℂ):Y) := by
    change r (r.symm (G (z,0))) = _
    rw [r.apply_symm_apply]
    simp [G]
  refine ⟨F,r.symm.injective.comp (OnePoint.coe_injective.comp inj),?_⟩
  apply r.injective.image_injective
  rw [circle]
  ext x
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨z,z.property,(zero z).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,⟨⟨z,hz⟩,rfl⟩,zero ⟨z,hz⟩⟩

/-- Specialization of the boundary-isotopy theorem to a sphere equipped
with a rounding theorem for its embedded topological circles. -/
theorem annulus_ends_of_rounding
    (rounding : ∀ {C : Set Y}, Nonempty (C ≃ₜ Circle) →
      ∃ h : Y ≃ₜ Y, h '' C = OnePoint.some '' Metric.sphere (0 : ℂ) 1)
    (sphere : S ≃ₜ Y) (e : Circle × I ≃ₜ A) (closed : IsClosed P)
    (dis : Disjoint A P) :
    CurveIsotopic P (annulusLevel e 0) (annulusLevel e 1) := by
  have b (t : I) : Bicollar (annulusLevel e t) := by
    let f : Circle → S := fun z => (e (z,t)).val
    have cf : Continuous f := continuous_subtypeVal.comp
      (e.continuous.comp (continuous_id.prodMk continuous_const))
    have fi : Injective f := fun _ _ h => congrArg Prod.fst (e.injective (Subtype.ext h))
    let g : Circle ≃ₜ ↥(annulusLevel e t) := (cf.isClosedEmbedding fi).isEmbedding.toHomeomorph
    obtain ⟨r,hr⟩ := rounding (C := sphere '' annulusLevel e t)
      ⟨((sphere.image _).symm.trans g.symm)⟩
    apply bicollar_of_round (sphere.trans r)
    exact (Set.image_comp (⇑r) (⇑sphere) (annulusLevel e t)).trans hr
  exact sphere_annulus_ends_isotopic sphere e closed dis (b 0) (b 1)

/-- Two unmarked rectangular disks glued at their matching end arcs
suffice for ambient isotopy of the two *boundary* curves, provided all
sphere circles can be rounded. -/
theorem joined_ends_of_rounding
    (rounding : ∀ {C : Set Y}, Nonempty (C ≃ₜ Circle) →
      ∃ h : Y ≃ₜ Y, h '' C = OnePoint.some '' Metric.sphere (0 : ℂ) 1)
    (sphere : S ≃ₜ Y) (closed : IsClosed P)
    (u v : ContinuousMap (I × I) S) (hu : Injective u) (hv : Injective v)
    (seam : ∀ x y : I × I, u x = v y ↔ x = y ∧ (x.1 = 0 ∨ x.1 = 1))
    (dis : Disjoint (range u ∪ range v) P) :
    CurveIsotopic P (joinedLevel u v 0) (joinedLevel u v 1) := by
  obtain ⟨e,he⟩ := annulus_from_rectangles u v hu hv seam
  rw [← he,← he]
  exact annulus_ends_of_rounding rounding sphere e closed dis


section
open Pants
variable {P A : Set Y} {f g : ℝ → Y}

private theorem miss_annulus (e : Circle × I ≃ₜ A) {p : Y}
    (h : Disjoint (side (annulusLevel e 0) p) (annulusLevel e 1)) :
    Disjoint (side (annulusLevel e 0) p) A := by
  let F : Circle × I → Y := fun z => (e z).val
  have cf : Continuous F := continuous_subtypeVal.comp e.continuous
  have outside : F '' (univ ×ˢ Ioi (0 : I)) ⊆ (annulusLevel e 0)ᶜ := by
    rintro _ ⟨⟨z,t⟩,⟨_,ht⟩,rfl⟩ ⟨w,hw⟩
    have eq : e (w,0) = e (z,t) := Subtype.ext hw
    exact (show 0 < t from ht).ne (congrArg Prod.snd (e.injective eq))
  apply disjoint_left.mpr
  intro x hx ax
  obtain ⟨⟨z,t⟩,eq⟩ := e.surjective ⟨x,ax⟩
  have ne : t ≠ 0 := by
    rintro rfl
    exact side_sub _ _ hx ⟨z,congrArg Subtype.val eq⟩
  have mem : x ∈ F '' (univ ×ˢ Ioi (0 : I)) :=
    ⟨(z,t),⟨trivial,lt_of_le_of_ne (unitInterval.nonneg t)
      (fun h => ne (Subtype.ext h.symm))⟩,congrArg Subtype.val eq⟩
  apply disjoint_left.mp h _ (show F (z,1) ∈ annulusLevel e 1 from ⟨z,rfl⟩)
  unfold side
  rw [connectedComponentIn_eq hx]
  exact (positive_band cf).subset_connectedComponentIn mem outside
    ⟨(z,1),⟨trivial,zero_lt_one⟩,rfl⟩

/-- If the end circles of an embedded annulus on a sphere are essential
and freely homotopic off the marks, the entire annulus misses the marks.
No agreement of the homotopy track with the annulus is required. -/
theorem _root_.Surface.Curves.Free.annulus_disjoint (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f))
    (e : Circle × I ≃ₜ A) (left : range f = annulusLevel e 0)
    (right : range g = annulusLevel e 1) : Disjoint A P := by
  have sep : Disjoint (range f) (range g) := by
    rw [left,right]
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,eq⟩
    have h' : e (w,1) = e (z,0) := Subtype.ext eq
    exact one_ne_zero (congrArg Prod.snd (e.injective h'))
  obtain ⟨p,q,H⟩ := h.outer_sides hf hg fin ef sep
  rw [left,right] at H
  let e' := ((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph).trans e
  have rev (t : I) : annulusLevel e' t = annulusLevel e (σ t) := rfl
  have clear : Disjoint (side (annulusLevel e' 0) q) (annulusLevel e' 1) := by
    rw [rev,rev,unitInterval.symm_zero,unitInterval.symm_one]
    exact H.right_clear
  apply disjoint_right.mpr
  intro y hy
  rcases H.cover hy with a|b
  · exact disjoint_left.mp (miss_annulus e H.left_clear) a
  · rw [← unitInterval.symm_zero,← rev] at b
    exact disjoint_left.mp (miss_annulus e' clear) b

/-- In the presence of sphere circle rounding, a freely homotopic
essential pair bounding any embedded annulus is ambient isotopic rel P.
The collars and the avoidance of P are consequences. -/
theorem _root_.Surface.Curves.Free.isotopic_of_bounding_annulus
    (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f))
    (rounding : ∀ {C : Set Y}, Nonempty (C ≃ₜ Circle) →
      ∃ r : Y ≃ₜ Y, r '' C = OnePoint.some '' Metric.sphere (0 : ℂ) 1)
    (e : Circle × I ≃ₜ A) (left : range f = annulusLevel e 0)
    (right : range g = annulusLevel e 1) :
    CurveIsotopic P (range f) (range g) := by
  have av := h.annulus_disjoint hf hg fin ef e left right
  rw [left,right]
  exact annulus_ends_of_rounding rounding (Homeomorph.refl Y) e fin.isClosed av

/-- The two rectangular disks in this test can meet the curves right
along their horizontal boundaries, and need no separate avoidance data. -/
theorem _root_.Surface.Curves.Free.isotopic_of_two_rectangles
    (h : Free P f g) (hf : Simple f) (hg : Simple g)
    (fin : P.Finite) (ef : EssentialCurve P (range f))
    (rounding : ∀ {C : Set Y}, Nonempty (C ≃ₜ Circle) →
      ∃ r : Y ≃ₜ Y, r '' C = OnePoint.some '' Metric.sphere (0 : ℂ) 1)
    (u v : ContinuousMap (I × I) Y) (hu : Injective u) (hv : Injective v)
    (seam : ∀ x y : I × I, u x = v y ↔ x = y ∧ (x.1 = 0 ∨ x.1 = 1))
    (left : range f = joinedLevel u v 0) (right : range g = joinedLevel u v 1) :
    CurveIsotopic P (range f) (range g) := by
  obtain ⟨e,he⟩ := annulus_from_rectangles u v hu hv seam
  exact h.isotopic_of_bounding_annulus hf hg fin ef rounding e
    (left.trans (he 0).symm) (right.trans (he 1).symm)

end
end Surface.Annulus
end
