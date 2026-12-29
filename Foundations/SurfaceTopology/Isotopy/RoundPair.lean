/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.SphereAnnulus

@[expose] public section
open Surface.Annulus Surface.Bigon Surface.Separation Surface.Curves
/-! # Relative isotopy of roundable sphere circles

A small common circle about the inside pole lies in both inner
Jordan domains. The two annuli connecting it to the original circles
avoid both poles. All constructions are topological.
-/
open Surface Thurston Thurston.Sphere Set Function Topology
open scoped Thurston.Sphere OnePoint unitInterval
noncomputable section
namespace Surface.Isotopy
open Pants

private theorem small_circle {W : Set Y} (op : IsOpen W) {q : Y} (hq : q ∈ W)
    (j : ℂ → Y) (cj : Continuous j) (oj : IsOpenMap j) (ij : Injective j)
    (zero : j 0 = q) :
    ∃ K : Set Y, Nonempty (K ≃ₜ Circle) ∧ K ⊆ W ∧ q ∉ K ∧ side K q ⊆ W := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    ((op.preimage cj).mem_nhds (show (0:ℂ) ∈ j ⁻¹' W by change j 0 ∈ W; rw [zero]; exact hq))
  let s := r/2
  have hs : 0 < s := by dsimp [s]; linarith
  let K := j '' Metric.sphere (0:ℂ) s
  let B := j '' Metric.ball (0:ℂ) s
  let T := j '' Metric.closedBall (0:ℂ) s
  have kw : K ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩
    apply sub
    rw [Metric.mem_ball, Metric.mem_sphere.mp hz]
    dsimp [s]; linarith
  have bw : B ⊆ W := image_subset_iff.mpr (fun z hz => sub
    (Metric.ball_subset_ball (show s ≤ r by dsimp [s]; linarith) hz))
  have qb : q ∈ B := ⟨0,Metric.mem_ball_self hs,zero⟩
  have bk : Disjoint B K := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    obtain rfl := ij e
    exact (Metric.mem_ball.mp hx).ne (Metric.mem_sphere.mp hy)
  have qk : q ∉ K := disjoint_left.mp bk qb
  have hc : Nonempty (K ≃ₜ Circle) := by
    let f : Circle → Y := fun z => j (s * (z:ℂ))
    have cont : Continuous f := cj.comp (continuous_const.mul continuous_subtypeVal)
    have inj : Injective f := fun a b e => Subtype.ext
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') (ij e))
    have eq : range f = K := by
      ext z
      constructor
      · rintro ⟨w,rfl⟩
        refine ⟨s * (w:ℂ),?_,rfl⟩
        rw [mem_sphere_zero_iff_norm,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,Circle.norm_coe,mul_one]
      · rintro ⟨w,hw,rfl⟩
        have hn : ‖w‖ = s := mem_sphere_zero_iff_norm.mp hw
        let z : Circle := ⟨w/(s:ℂ),mem_sphere_zero_iff_norm.mpr (by rw
          [norm_div,hn,Complex.norm_real,Real.norm_of_nonneg hs.le,div_self hs.ne'])⟩
        exact ⟨z,congrArg j (by change (s:ℂ)*(w/(s:ℂ)) = w; field_simp)⟩
    exact ⟨((cont.isClosedEmbedding inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr eq)).symm⟩
  have tc : IsClosed T := ((isCompact_closedBall _ _).image cj).isClosed
  have bsub : side K q ⊆ B ∪ Tᶜ := by
    intro x hx
    by_cases ht : x ∈ T
    · left
      obtain ⟨w,hw,rfl⟩ := ht
      refine ⟨w,Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hw) ?_),rfl⟩
      intro e
      exact side_sub _ _ hx ⟨w,Metric.mem_sphere.mpr e,rfl⟩
    · exact Or.inr ht
  have dis : Disjoint B Tᶜ := disjoint_left.mpr fun x hx ht => ht
    (image_mono Metric.ball_subset_closedBall hx)
  have sb := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (oj _ Metric.isOpen_ball) tc.isOpen_compl dis bsub ⟨q,mem_connectedComponentIn qk,qb⟩
  exact ⟨K,hc,kw,qk,sb.trans bw⟩

/-- Two circles simultaneously roundable with respect to the same
ordered pair of poles are ambient isotopic fixing those poles. -/
theorem round_pair_isotopic {C D : Set Y} {p q : Y} (ne : p ≠ q)
    (hc : ∃ e : Y ≃ₜ Y, e '' C = OnePoint.some '' Metric.sphere (0:ℂ) 1 ∧
      e p = ∞ ∧ e q = ((0:ℂ):Y))
    (hd : ∃ e : Y ≃ₜ Y, e '' D = OnePoint.some '' Metric.sphere (0:ℂ) 1 ∧
      e p = ∞ ∧ e q = ((0:ℂ):Y)) :
    CurveIsotopic {p,q} C D := by
  obtain ⟨m,mc,mp,mq⟩ := hc
  obtain ⟨n,nd,np,nq⟩ := hd
  have geom {A : Set Y} (e : Y ≃ₜ Y)
      (rim : e '' A = OnePoint.some '' Metric.sphere (0:ℂ) 1)
      (ep : e p = ∞) (eq : e q = ((0:ℂ):Y)) :
      Nonempty (A ≃ₜ Circle) ∧ Disjoint A {p,q} ∧ q ∉ side A p := by
    let k := e.symm ∘ OnePoint.some
    have ck : Continuous k := e.symm.continuous.comp OnePoint.continuous_coe
    have ik : Injective k := e.symm.injective.comp OnePoint.coe_injective
    have r : k '' Metric.sphere (0:ℂ) 1 = A := by
      unfold k
      rw [image_comp,← rim,e.image_symm,e.injective.preimage_image]
    let f : Circle → Y := fun z => k z
    have rr : range f = A := by
      rw [← r]
      ext z
      constructor
      · rintro ⟨w,rfl⟩
        exact ⟨w,w.property,rfl⟩
      · rintro ⟨w,hw,rfl⟩
        exact ⟨⟨w,hw⟩,rfl⟩
    have cf : Continuous f := ck.comp continuous_subtypeVal
    have fi : Injective f := ik.comp Subtype.val_injective
    have circ : Nonempty (A ≃ₜ Circle) := ⟨((cf.isClosedEmbedding fi).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr rr)).symm⟩
    have away : Disjoint A {p,q} := by
      apply disjoint_right.mpr
      rintro x (rfl|rfl) mem
      · obtain ⟨z,hz,h⟩ := rim.subset ⟨_,mem,ep⟩
        exact OnePoint.coe_ne_infty z h
      · obtain ⟨z,hz,h⟩ := rim.subset ⟨_,mem,eq⟩
        have zz : z = 0 := OnePoint.coe_injective h
        subst z
        simp at hz
    have no : q ∉ side A p := by
      let B := k '' Metric.ball (0:ℂ) 1
      have qb : q ∈ B := ⟨0,Metric.mem_ball_self zero_lt_one,e.symm_apply_eq.mpr eq.symm⟩
      let T := k '' Metric.closedBall (0:ℂ) 1
      have pt : p ∉ T := by
        rintro ⟨z,_,h⟩
        have ee : (z:Y) = ∞ := (e.symm_apply_eq.mp h).trans ep
        exact OnePoint.coe_ne_infty z ee
      have tc : IsClosed T := ((isCompact_closedBall _ _).image ck).isClosed
      have cover : side A p ⊆ B ∪ Tᶜ := by
        intro x hx
        by_cases ht : x ∈ T
        · left
          obtain ⟨z,hz,rfl⟩ := ht
          refine ⟨z,Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hz) ?_),rfl⟩
          intro e'
          exact side_sub _ _ hx (r.subset ⟨z,Metric.mem_sphere.mpr e',rfl⟩)
        · exact Or.inr ht
      have dis : Disjoint B Tᶜ := disjoint_left.mpr fun _ h h' =>
        h' (image_mono Metric.ball_subset_closedBall h)
      have bo : IsOpen B := (e.symm.isOpenMap.comp OnePoint.isOpenEmbedding_coe.isOpenMap) _ Metric.isOpen_ball
      have s := isPreconnected_connectedComponentIn.subset_left_of_subset_union
        tc.isOpen_compl bo
        dis.symm (cover.trans (union_comm _ _).subset)
        ⟨p,mem_connectedComponentIn (disjoint_right.mp away (by simp)),pt⟩
      exact fun h => s h (image_mono Metric.ball_subset_closedBall qb)
    exact ⟨circ,away,no⟩
  obtain ⟨c,ac,sc⟩ := geom m mc mp mq
  obtain ⟨d,ad,sd⟩ := geom n nd np nq
  have qsC : q ∈ side C q := mem_connectedComponentIn (disjoint_right.mp ac (by simp))
  have qsD : q ∈ side D q := mem_connectedComponentIn (disjoint_right.mp ad (by simp))
  obtain ⟨K,k,sub,qk,sideK⟩ := small_circle
    ((open_side_of_circle c q).inter (open_side_of_circle d q)) ⟨qsC,qsD⟩
    (m.symm ∘ OnePoint.some) (m.symm.continuous.comp OnePoint.continuous_coe)
    (m.symm.isOpenMap.comp OnePoint.isOpenEmbedding_coe.isOpenMap)
    (m.symm.injective.comp OnePoint.coe_injective) (m.symm_apply_eq.mpr mq.symm)
  have aux {A : Set Y} (a : Nonempty (A ≃ₜ Circle)) (av : Disjoint A {p,q})
      (sep : q ∉ side A p) (subA : K ⊆ side A q) (ss : side K q ⊆ side A q) :
      CurveIsotopic {p,q} A K := by
    have pq : Disjoint (side A p) (side A q) := disjoint_left.mpr fun z zp zq =>
      sep (same zq zp ▸ mem_connectedComponentIn (disjoint_right.mp av (by simp : q ∈ ({p,q}:Set Y))))
    have pk : p ∉ K := fun h => disjoint_left.mp pq
      (mem_connectedComponentIn (disjoint_right.mp av (by simp))) (subA h)
    have ak : Disjoint K {p,q} := disjoint_right.mpr (by rintro z (rfl|rfl); exact pk; exact qk)
    have outer : OuterSides ({p,q}:Set Y) A K p q :=
      ⟨by simp,by simp,pq.mono_right ss,pq.mono_right subA,
        disjoint_left.mpr (fun _ h i => side_sub _ _ (ss h) i),
        by rintro z (rfl|rfl)
           · exact Or.inl (mem_connectedComponentIn (disjoint_right.mp av (by simp)))
           · exact Or.inr (mem_connectedComponentIn qk)⟩
    obtain ⟨e,l,r⟩ := outer.annulus_of_circles a k av ak
      (disjoint_left.mpr fun z az kz => side_sub _ _ (subA kz) az)
    have iso := annulus_ends_of_rounding (fun h => round_sphere_circle h) (Homeomorph.refl Y) e
      (by simp) (outer.region a k).2.1
    exact (congrArg₂ (CurveIsotopic {p,q}) l r).mpr iso
  exact (aux c ac sc (sub.trans inter_subset_left) (sideK.trans inter_subset_left)).trans
    (aux d ad sd (sub.trans inter_subset_right) (sideK.trans inter_subset_right)).symm

end Surface.Isotopy
end
