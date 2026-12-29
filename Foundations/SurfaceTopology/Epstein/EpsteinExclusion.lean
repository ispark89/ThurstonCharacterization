/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Epstein.EpsteinDetector
@[expose] public section
open Surface.Annulus Surface.Bigon Surface.Disk
/-! Epstein, Curves on 2-manifolds and isotopies, Lemma 2.4, equal-class case on oriented surfaces. The circle-valued dual replaces the pinch to a torus. -/
open Set Function Filter Topology Surface Thurston Metric
open scoped unitInterval ComplexConjugate
noncomputable section
namespace Surface.Epstein.Cut
open Surface.Curves
open ModTwo
variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  [SecondCountableTopology S] [OrientedSurface S] (D : Cut S)
  {f g : ℝ → S}

/-- A circle-valued dual from an arbitrary return path. Only the germ
of the negative-real fiber on the core matters. No simplicity of the
return path and no regularity of the fiber elsewhere are assumed. -/
theorem transverse_level (hf : Simple f) (core : D.level mid = range f)
    {G : Set S} (cl : IsClosed G) (out : Disjoint (range D.b) G)
    (ret : JoinedIn (D.level mid ∪ G)ᶜ (D.edge false 1).val (D.edge true 1).val) :
    ∃ w : C(S,Circle), Straddles w f ∧ range f ∩ fiber w = {D.b (1,mid)} ∧
      Disjoint G (fiber w) ∧
      (∀ᶠ x in 𝓝 (D.b (1,mid)), ∀ z t, x = D.b (z,t) → (x ∈ fiber w ↔ z = 1)) := by
  obtain ⟨w,j,j1,off,cross,germ,sign⟩ := Transport.detector D cl out ret
  let Z (z : Circle) := D.b (j z,mid)
  have center : Z 1 = D.b (1,mid) := by simp [Z,j1]
  have hit : range f ∩ fiber w = {D.b (1,mid)} := by
    rw [← core]
    ext x
    constructor
    · rintro ⟨⟨u,rfl⟩,m⟩
      obtain ⟨z,rfl⟩ := j.surjective u
      rw [(cross z).mp m,j1]; rfl
    · rintro rfl
      exact ⟨⟨1,rfl⟩,by rw [← center]; exact (cross 1).mpr rfl⟩
  refine ⟨w,?_,hit,?_,germ⟩
  · intro t ht W hw
    have atCenter : f t = D.b (1,mid) := by
      have h : f t ∈ range f ∩ fiber w := ⟨mem_range_self t,ht⟩
      rwa [hit,mem_singleton_iff] at h
    let u : Circle → range f := fun z => ⟨Z z,by rw [← core]; exact ⟨j z,rfl⟩⟩
    have cu : Continuous u := (D.b.continuous.comp (j.continuous.prodMk continuous_const)).subtype_mk _
    have eq : u 1 = rangeFactorization f t := Subtype.ext (center.trans atCenter.symm)
    have near : ∀ᶠ z in 𝓝 (1:Circle), u z ∈ rangeFactorization f '' W :=
      cu.continuousAt.preimage_mem_nhds (by rw [eq]; exact hf.cover.isOpenMap.image_mem_nhds hw)
    have m := (Circle.exp.continuous.continuousAt (x:=0)).eventually
      (show ∀ᶠ z in 𝓝 (Circle.exp 0), _ by rw [Circle.exp_zero]; exact near.and sign)
    obtain ⟨a,b,⟨la,lb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
    obtain ⟨d,dp,db⟩ := exists_between (lt_min lb Real.pi_pos)
    obtain ⟨e,ep,ea⟩ := exists_between (lt_min (neg_pos.mpr la) Real.pi_pos)
    obtain ⟨⟨p,hp,pq⟩,ps⟩ := sub (show d ∈ Ioo a b from ⟨la.trans dp,db.trans_le (min_le_left _ _)⟩)
    obtain ⟨⟨q,hq,qe⟩,qs⟩ := sub (show -e ∈ Ioo a b from
      ⟨by linarith [ea.trans_le (min_le_left _ _)],(neg_neg_of_pos ep).trans lb⟩)
    have pz : f p = Z (Circle.exp d) := congrArg Subtype.val pq
    have qz : f q = Z (Circle.exp (-e)) := congrArg Subtype.val qe
    refine ⟨⟨p,hp,?_⟩,⟨q,hq,?_⟩⟩
    · rw [pz]
      apply ps.1.mpr
      rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi dp (db.trans_le (min_le_right _ _))
    · rw [qz]
      apply qs.2.mpr
      rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_neg]
      exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi ep (ea.trans_le (min_le_right _ _)))
  · apply disjoint_left.mpr
    intro x hx h
    have e : (1:Circle) = Circle.exp Real.pi := (off x hx).symm.trans h
    have k := congrArg (fun z : Circle => z.val) e
    simp only [Circle.coe_one,Circle.coe_exp,Complex.exp_pi_mul_I] at k
    norm_num at k

theorem return_cocycle (hf : Simple f) (hg : Simple g) (core : D.level mid = range f)
    (out : Disjoint (range D.b) (range g))
    (ret : JoinedIn (D.level mid ∪ range g)ᶜ (D.edge false 1).val (D.edge true 1).val) :
    ∃ c : Cocycle S, c.eval (loop f) = 1 ∧ c.eval (loop g) = 0 := by
  have cl := (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace).isClosed
  obtain ⟨w,r,a,b,_⟩ := D.transverse_level hf core cl out ret
  exact ⟨pullback w,one_hit_values w hf hg r a b⟩

/-- The actual return loop and its dual have the same transverse germ.
The statement does not claim the loop is simple away from the crossing. -/
theorem DoubleCap.representative (hf : Simple f) (hg : Simple g)
    (core : D.level mid = range f) {out : Disjoint (range D.b) (range g)}
    (h : D.DoubleCap out) :
    ∃ (L : Path (D.b (1,0)) (D.b (1,0))) (w : C(S,Circle)),
      Disjoint (range L) (range g) ∧
      (∀ t : I, L (half t) = D.b (1,t)) ∧
      (∀ t : I, L t ∈ range f ↔ t = half mid) ∧
      (∀ᶠ x in 𝓝 (D.b (1,mid)), x ∈ range L ↔ x ∈ fiber w) ∧
      Straddles w f ∧ range f ∩ fiber w = {D.b (1,mid)} ∧ Disjoint (range g) (fiber w) ∧
      (pullback w).eval (loop f) = 1 ∧ (pullback w).eval (loop g) = 0 := by
  have cl := (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace).isClosed
  obtain ⟨L,av,first,once⟩ := h.transverse D hg
  obtain ⟨w,r,a,b,germ⟩ := D.transverse_level hf core cl out (h.return_path D hg)
  refine ⟨L,w,av,first,by rwa [← core],?_,r,a,b,one_hit_values w hf hg r a b⟩
  have k := (isClosed_Ici (a:=mid)).isCompact.image L.continuous
  have m : D.b (1,mid) ∉ L '' Ici mid := by
    rintro ⟨t,ht,e⟩
    have eq := (once t).mp (show L t ∈ D.level mid from ⟨1,e.symm⟩)
    rw [eq] at ht
    exact (show (1:ℝ)/2 ≤ (1/2)/2 from ht) |>.not_gt (by norm_num)
  have inn : D.b (1,mid) ∈ interior (range D.b) :=
    surface_annulus_inner (D.b.continuous.isClosedEmbedding D.inj).isEmbedding.toHomeomorph
      1 mid (by norm_num [mid]) (by norm_num [mid])
  filter_upwards [germ,k.isClosed.isOpen_compl.mem_nhds m,isOpen_interior.mem_nhds inn] with x e n i
  constructor
  · rintro ⟨t,rfl⟩
    have lt : t < mid := lt_of_not_ge (fun a => n ⟨t,a,rfl⟩)
    let s : I := ⟨2*t.val,by constructor <;> linarith [t.property.1,show t.val < 1/2 from lt]⟩
    have q : t = half s := Subtype.ext (show t.val = 2*t.val/2 by ring)
    exact (e 1 s ((congrArg L q).trans (first s))).mpr rfl
  · intro j
    obtain ⟨⟨z,t⟩,hz⟩ := interior_subset i
    have zz := (e z t hz.symm).mp j
    subst z
    exact ⟨half t,(first t).trans hz⟩

theorem no_return (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (core : D.level mid = range f) (out : Disjoint (range D.b) (range g)) :
    ¬ JoinedIn (D.level mid ∪ range g)ᶜ (D.edge false 1).val (D.edge true 1).val := by
  intro ret
  have cl := (isCompact_iff_compactSpace.mpr hg.circle.some.symm.compactSpace).isClosed
  obtain ⟨w,r,a,b,_⟩ := D.transverse_level hf core cl out ret
  exact one_hit_obstruction w hf hg free r a b

theorem not_double_cap (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (core : D.level mid = range f) (out : Disjoint (range D.b) (range g)) :
    ¬ D.DoubleCap out :=
  fun h => D.no_return hf hg free core out (h.return_path D hg)

theorem exact_annulus (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (core : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (essential : ¬ BoundsDisk (range g))
    (model : PlaneOrSphere (pathComponent (D.beta out 0))) : Exact f g :=
  (D.exact_or_double hf hg free core out essential model).resolve_right
    (D.not_double_cap hf hg free core out)
theorem disjoint_isotopy (hf : Simple f) (hg : Simple g) (free : Free ∅ f g)
    (core : D.level mid = range f) (out : Disjoint (range D.b) (range g))
    (essential : ¬ BoundsDisk (range g))
    (model : PlaneOrSphere (pathComponent (D.beta out 0))) :
    CurveIsotopic ∅ (range f) (range g) := by
  obtain ⟨W,e,a,b⟩ := D.exact_annulus hf hg free core out essential model
  have iso := surface_annulus_boundary_isotopic_general e isClosed_empty (disjoint_empty _)
  rw [a,b] at iso
  exact iso.symm
end Surface.Epstein.Cut
end
open Surface.Epstein
#print axioms Cut.return_cocycle
#print axioms Cut.not_double_cap
#print axioms Cut.exact_annulus
