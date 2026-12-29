/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Disk.SurfaceInvariance
public import Foundations.SurfaceTopology.Annulus.AnnulusCollars

@[expose] public section
open Surface.Bigon Surface.Disk Surface.Curves
/-! # Annulus slides on general surfaces -/
open Set Function Surface Thurston Thurston.Sphere Topology
open scoped unitInterval OnePoint
noncomputable section
namespace Surface.Annulus
variable {S : Type} [TopologicalSpace S] [T2Space S] {A P : Set S}

private def surfaceMidI : I := ⟨1/2,by norm_num,by norm_num⟩
private def surfaceNextI : I := ⟨3/4,by norm_num,by norm_num⟩

/-- An unmarked exterior collar suffices to slide the boundary to the
central circle. The doubled parametrization is obtained by gluing along
the common zero slice. -/
private theorem slide_to_middle_of_frontier
    (front : ∀ {B : Set S} (E : Circle × I ≃ₜ B) (x : B), x.val ∈ frontier B →
      (E.symm x).2 = 0 ∨ (E.symm x).2 = 1) (e : Circle × I ≃ₜ A)
    (dis : Disjoint A P) (collar : OutsideCollar P e) :
    CurveIsotopic P (annulusLevel e 0) (annulusLevel e surfaceMidI) := by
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
  have hmid : annulusLevel E surfaceMidI = annulusLevel e 0 := by
    apply congrArg Set.range
    funext z
    change F (z,surfaceMidI) = _
    rcases spec z surfaceMidI with ⟨s,hs,_,h⟩|⟨_,_,ht,_⟩
    · rw [h, show s = 0 from by norm_num [surfaceMidI] at hs; exact hs, c0]
    · norm_num [surfaceMidI] at ht
  have hnext : annulusLevel E surfaceNextI = annulusLevel e surfaceMidI := by
    apply congrArg Set.range
    funext z
    change F (z,surfaceNextI) = _
    rcases spec z surfaceNextI with ⟨_,_,ht,_⟩|⟨s,hs,_,h⟩
    · norm_num [surfaceNextI] at ht
    · rw [h,show s = surfaceMidI from Subtype.ext (by norm_num [surfaceMidI,surfaceNextI] at hs ⊢; exact hs)]
  rw [← hmid,← hnext]
  exact annulus_level_isotopic_general E clear (front E) surfaceMidI surfaceNextI
    (by norm_num [surfaceMidI]) (by norm_num [surfaceMidI]) (by norm_num [surfaceNextI]) (by norm_num [surfaceNextI])


omit [T2Space S] in
private theorem surface_positive_band {f : Circle × I → S} (cf : Continuous f) :
    IsPreconnected (f '' (univ ×ˢ Ioi (0:I))) :=
  (isPreconnected_univ.prod isPreconnected_Ioi).image f cf.continuousOn


private theorem surface_adapted_bicollar (e : Circle × I ≃ₜ A)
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


/-- A bicollared end of a closed embedded annulus admits an exterior
collar in any Hausdorff surface. The end is on the frontier by invariance
of domain, so a bicollar has a point in the exterior. Its connected
one-sided band avoids both end circles and hence cannot enter the annulus. -/
theorem surface_outside_collar_of_bicollar [ChartedSpace Plane S]
    (e : Circle × I ≃ₜ A) (closed : IsClosed P) (dis : Disjoint A P)
    (b : Bicollar (annulusLevel e 0)) : OutsideCollar P e := by
  obtain ⟨F,inj,zero⟩ := surface_adapted_bicollar e b
  let D := annulusLevel e 1
  have dcl : IsClosed D := (isCompact_range
    (continuous_subtypeVal.comp (e.continuous.comp (continuous_id.prodMk continuous_const)))).isClosed
  have sep (z : Circle) : (e (z,0)).val ∉ D := by
    rintro ⟨w,h⟩
    exact zero_ne_one ((congrArg Prod.snd (e.injective (Subtype.ext h))).symm)
  obtain ⟨u,v,_,ov,hu,hv,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0:ℝ)))
    ((closed.union dcl).isOpen_compl.preimage F.continuous)
    (by
      rintro ⟨z,t⟩ ⟨_,ht⟩
      change t = 0 at ht
      change F (z,t) ∉ P ∪ D
      rw [ht,zero]
      exact fun h => h.elim (disjoint_left.mp dis (e _).property) (sep z))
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
  let y := (e (1,0)).val
  have yf : y ∈ frontier A := surface_annulus_end_frontier e 1 0 (Or.inl rfl)
  have yi : y ∈ interior (range G) := by
    have eq : G (1,surfaceMidI) = y := by change F (1,l surfaceMidI) = _; rw [show l surfaceMidI = 0 by norm_num [l,surfaceMidI],zero]
    rw [← eq]
    exact surface_annulus_inner E 1 surfaceMidI (by norm_num [surfaceMidI]) (by norm_num [surfaceMidI])
  have ycl : y ∈ closure Aᶜ := by rw [closure_compl]; exact yf.2
  obtain ⟨w,hw,wo⟩ := mem_closure_iff.mp ycl _ isOpen_interior yi
  obtain ⟨⟨a,t⟩,eq⟩ := interior_subset hw
  have outside : F (a,l t) ∉ A := by change G (a,t) ∉ A; rwa [eq]
  have lt0 : l t ≠ 0 := by intro h; rw [h,zero] at outside; exact outside (e _).property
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
  have clear : Disjoint (range c) (P ∪ D) := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨b,s⟩,rfl⟩
    apply sub (a := (b,l t * s.val))
    refine ⟨hu trivial,bound ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg s.property.1]
    have ab : |l t| < δ := by
      rw [show l t = δ * (t.val - 1/2) from rfl,abs_mul,abs_of_pos pos]
      exact (mul_lt_of_lt_one_right pos (abs_lt.mpr
        ⟨by linarith [t.property.1],by linarith [t.property.2]⟩))
    exact (mul_le_of_le_one_right (abs_nonneg _) s.property.2).trans_lt ab
  refine ⟨c,ci,clear.mono_right subset_union_left,c0,?_⟩
  intro z s hs
  let T := c '' (univ ×ˢ Ioi (0:I))
  have co : IsPreconnected T := surface_positive_band c.continuous
  have hit : F (a,l t) ∈ T := by
    refine ⟨(a,1),⟨trivial,zero_lt_one⟩,?_⟩
    change F (a,l t * 1) = _
    rw [mul_one]
  have avoid : T ⊆ (frontier A)ᶜ := by
    rintro _ ⟨⟨w,q⟩,⟨_,hq⟩,rfl⟩ h
    have acl : IsClosed A := (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed
    let x : A := ⟨c (w,q),by rw [← acl.closure_eq]; exact h.1⟩
    rcases surface_annulus_frontier e x h with b0|b1
    · have eq : c (w,q) = (e ((e.symm x).1,0)).val := by
        rw [← b0,Prod.mk.eta,e.apply_symm_apply]
      exact (show (0:I) < q from hq).ne
        (congrArg Prod.snd (ci ((c0 _).trans eq.symm)))
    · have eq : c (w,q) = (e ((e.symm x).1,1)).val := by
        rw [← b1,Prod.mk.eta,e.apply_symm_apply]
      exact disjoint_left.mp clear (mem_range_self _) (Or.inr ⟨_,eq.symm⟩)
  have acl : IsClosed A := (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed
  have split : T ⊆ Aᶜ ∪ interior A := by
    intro x hx
    by_cases xa : x ∈ A
    · exact Or.inr (by by_contra ni; exact avoid hx ⟨subset_closure xa,ni⟩)
    · exact Or.inl xa
  have out := co.subset_left_of_subset_union acl.isOpen_compl isOpen_interior
    (disjoint_left.mpr (fun x hx hi => hx (interior_subset hi))) split
    ⟨F (a,l t),hit,outside⟩
  exact out ⟨(z,s),⟨trivial,lt_of_le_of_ne (unitInterval.nonneg s) (fun h => hs (Subtype.ext h.symm))⟩,rfl⟩

/-- The boundary circles of an unmarked embedded annulus with bicollared
ends are ambient isotopic on every compact topological surface. -/
theorem surface_annulus_ends_isotopic_general [ChartedSpace Plane S]
    (e : Circle × I ≃ₜ A) (closed : IsClosed P) (dis : Disjoint A P)
    (left : Bicollar (annulusLevel e 0)) (right : Bicollar (annulusLevel e 1)) :
    CurveIsotopic P (annulusLevel e 0) (annulusLevel e 1) := by
  let f := ((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph).trans e
  have rev (t : I) : annulusLevel f t = annulusLevel e (σ t) := rfl
  have ini : annulusLevel f 0 = annulusLevel e 1 := by rw [rev,unitInterval.symm_zero]
  have mid : annulusLevel f surfaceMidI = annulusLevel e surfaceMidI := by
    rw [rev,show σ surfaceMidI = surfaceMidI from Subtype.ext (by norm_num [surfaceMidI])]
  have h := slide_to_middle_of_frontier (fun E => surface_annulus_frontier E) e dis
    (surface_outside_collar_of_bicollar e closed dis left)
  have k := slide_to_middle_of_frontier (fun E => surface_annulus_frontier E) f dis
    (surface_outside_collar_of_bicollar f closed dis (ini.symm ▸ right))
  rw [ini,mid] at k
  exact h.trans k.symm




set_option linter.unusedSectionVars false in
theorem surface_annulus_ends_isotopic [CompactSpace S] [ChartedSpace Plane S]
    (e : Circle × I ≃ₜ A) (closed : IsClosed P) (dis : Disjoint A P)
    (left : Bicollar (annulusLevel e 0)) (right : Bicollar (annulusLevel e 1)) :
    CurveIsotopic P (annulusLevel e 0) (annulusLevel e 1) :=
  surface_annulus_ends_isotopic_general e closed dis left right

end Surface.Annulus
end
