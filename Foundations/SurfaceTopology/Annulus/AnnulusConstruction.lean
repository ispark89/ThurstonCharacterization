/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.SurfaceTopology.Annulus.AnnularIsotopy
public import Foundations.SurfaceTopology.Pants.JordanNesting

@[expose] public section
open Surface.Curves
/-! # Building a closed annulus from two rectangles

Cut along two disjoint transverse arcs. The two rectangular disks have
oppositely traversed angular intervals, with corresponding vertical edges
identified pointwise. The map out of their disjoint union descends through
the semicircle quotient. Its fibers are computed explicitly to give an
embedding, with a prescribed parametrization on every horizontal slice.
-/
open Set Function Surface Thurston Topology
open scoped unitInterval
noncomputable section
namespace Surface.Annulus

private def upperArc (s : I) : Circle := Circle.exp (s.val * Real.pi)
private def lowerArc (s : I) : Circle := Circle.exp (-s.val * Real.pi)

private theorem semicircle_cover (z : Circle) :
    (∃ s : I, upperArc s = z) ∨ (∃ s : I, lowerArc s = z) := by
  have hp := Real.pi_pos
  rcases le_total 0 (z : ℂ).arg with h|h
  · left
    refine ⟨⟨(z:ℂ).arg / Real.pi, div_nonneg h hp.le,
      (div_le_one hp).mpr (Complex.arg_le_pi _)⟩,?_⟩
    change Circle.exp ((z:ℂ).arg / Real.pi * Real.pi) = _
    rw [div_mul_cancel₀ _ hp.ne',Circle.exp_arg]
  · right
    refine ⟨⟨-(z:ℂ).arg / Real.pi, div_nonneg (neg_nonneg.mpr h) hp.le,
      (div_le_one hp).mpr (by linarith [Complex.neg_pi_lt_arg (z:ℂ)])⟩,?_⟩
    change Circle.exp (-(-(z:ℂ).arg / Real.pi) * Real.pi) = _
    rw [← neg_div,neg_neg,div_mul_cancel₀ _ hp.ne',Circle.exp_arg]

private theorem semicircle_eq {a b : ℝ} :
    Circle.exp (a * Real.pi) = Circle.exp (b * Real.pi) ↔
      ∃ n : ℤ, a = b + n * 2 := by
  rw [Circle.exp_eq_exp]
  refine exists_congr (fun n => ?_)
  rw [show b * Real.pi + (n:ℝ) * (2 * Real.pi) =
    (b + (n:ℝ) * 2) * Real.pi by ring]
  exact mul_left_inj' Real.pi_pos.ne'

private theorem upper_injective : Injective upperArc := by
  intro x y h
  obtain ⟨n,hn⟩ := semicircle_eq.mp h
  have a : (-1:ℤ) < n := by
    have : (-1:ℝ) < n := by linarith [x.property.1, y.property.2]
    exact_mod_cast this
  have b : n < 1 := by
    have : (n:ℝ) < 1 := by linarith [x.property.2, y.property.1]
    exact_mod_cast this
  have : n = 0 := by omega
  subst n
  exact Subtype.ext (by simpa using hn)

private theorem lower_injective : Injective lowerArc := by
  intro x y h
  obtain ⟨n,hn⟩ := semicircle_eq.mp h
  apply upper_injective
  apply semicircle_eq.mpr
  refine ⟨-n,?_⟩
  rw [Int.cast_neg]
  linarith

private theorem meet_arcs (x y : I) :
    upperArc x = lowerArc y ↔ x = y ∧ (x = 0 ∨ x = 1) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := semicircle_eq.mp h
    have a : (0:ℤ) ≤ n := by
      have : (0:ℝ) ≤ n := by linarith [x.property.1, y.property.1]
      exact_mod_cast this
    have b : n ≤ 1 := by
      have : (n:ℝ) ≤ 1 := by linarith [x.property.2, y.property.2]
      exact_mod_cast this
    interval_cases n <;> norm_num at hn
    · have hx : x = 0 := Subtype.ext (by change x.val = 0; linarith [x.property.1, y.property.1])
      have hy : y = 0 := Subtype.ext (by change y.val = 0; linarith [x.property.1, y.property.1])
      exact ⟨hx.trans hy.symm,Or.inl hx⟩
    · have hx : x = 1 := Subtype.ext (by change x.val = 1; linarith [x.property.2, y.property.2])
      have hy : y = 1 := Subtype.ext (by change y.val = 1; linarith [x.property.2, y.property.2])
      exact ⟨hx.trans hy.symm,Or.inr hx⟩
  · rintro ⟨rfl,h|h⟩
    · subst x
      exact semicircle_eq.mpr ⟨0,by norm_num⟩
    · subst x
      exact semicircle_eq.mpr ⟨1,by norm_num⟩

private def cut : ContinuousMap ((I × I) ⊕ (I × I)) (Circle × I) :=
  ⟨Sum.elim (fun v => (upperArc v.1,v.2)) (fun v => (lowerArc v.1,v.2)),
    continuous_sum_dom.mpr ⟨
      (Circle.exp.continuous.comp
        ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)).prodMk continuous_snd,
      (Circle.exp.continuous.comp
        ((continuous_subtypeVal.comp continuous_fst).neg.mul continuous_const)).prodMk continuous_snd⟩⟩

private theorem cut_surj : Surjective cut := by
  rintro ⟨z,t⟩
  rcases semicircle_cover z with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact ⟨Sum.inl (x,t),rfl⟩
  · exact ⟨Sum.inr (x,t),rfl⟩

variable {S : Type} [TopologicalSpace S] [T2Space S]
  (u v : ContinuousMap (I × I) S)

/-- Horizontal arcs on the two rectangles, including their common endpoints. -/
def joinedLevel (t : I) : Set S :=
  range (fun s : I => u (s,t)) ∪ range (fun s : I => v (s,t))

/-- Gluing two embedded rectangles along their two corresponding end
edges constructs an annulus. The seam condition both matches the edge
parametrizations and excludes any additional intersection. -/
theorem annulus_from_rectangles (hu : Injective u) (hv : Injective v)
    (seam : ∀ x y : I × I, u x = v y ↔ x = y ∧ (x.1 = 0 ∨ x.1 = 1)) :
    ∃ e : Circle × I ≃ₜ ↥(range u ∪ range v),
      ∀ t, annulusLevel e t = joinedLevel u v t := by
  let W : ContinuousMap ((I × I) ⊕ (I × I)) S :=
    ⟨Sum.elim u v, continuous_sum_dom.mpr ⟨u.continuous,v.continuous⟩⟩
  have cross (x y : I × I) : W (Sum.inl x) = W (Sum.inr y) ↔
      cut (Sum.inl x) = cut (Sum.inr y) := by
    change u x = v y ↔ (upperArc x.1,x.2) = (lowerArc y.1,y.2)
    rw [seam,Prod.mk.injEq,Prod.mk.injEq,meet_arcs,and_right_comm]
  have fibers (x y) : W x = W y ↔ cut x = cut y := by
    cases x <;> cases y
    · rename_i x y
      change u x = u y ↔ (upperArc x.1,x.2) = (upperArc y.1,y.2)
      rw [hu.eq_iff,Prod.mk.injEq,Prod.mk.injEq,upper_injective.eq_iff]
    · exact cross _ _
    · rw [eq_comm,eq_comm (a := cut _)]
      exact cross _ _
    · rename_i x y
      change v x = v y ↔ (lowerArc x.1,x.2) = (lowerArc y.1,y.2)
      rw [hv.eq_iff,Prod.mk.injEq,Prod.mk.injEq,lower_injective.eq_iff]
  have qt := cut.continuous.isClosedMap.isQuotientMap cut.continuous cut_surj
  have fact : FactorsThrough (⇑W) (⇑cut) := fun x y => (fibers x y).mpr
  let F := qt.lift W fact
  have val (x) : F (cut x) = W x := DFunLike.congr_fun (qt.lift_comp W fact) x
  have inj : Injective F := by
    intro x y
    obtain ⟨i,rfl⟩ := cut_surj x
    obtain ⟨j,rfl⟩ := cut_surj y
    rw [val,val]
    exact (fibers i j).mp
  have img : range F = range u ∪ range v := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨i,rfl⟩ := cut_surj z
      rw [val]
      cases i with
      | inl y => exact Or.inl ⟨y,rfl⟩
      | inr y => exact Or.inr ⟨y,rfl⟩
    · rintro (⟨y,rfl⟩|⟨y,rfl⟩)
      · exact ⟨_,val (Sum.inl y)⟩
      · exact ⟨_,val (Sum.inr y)⟩
  let e := (F.continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr img)
  refine ⟨e,fun t => ?_⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    rcases semicircle_cover z with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact Or.inl ⟨a,(val (Sum.inl (a,t))).symm⟩
    · exact Or.inr ⟨a,(val (Sum.inr (a,t))).symm⟩
  · rintro (⟨y,rfl⟩|⟨y,rfl⟩)
    · exact ⟨upperArc y,val (Sum.inl (y,t))⟩
    · exact ⟨lowerArc y,val (Sum.inr (y,t))⟩

/-- Ambient isotopy obtained entirely from rectangular gluing data.
The two end levels contain the ambient frontier of the rectangle union. -/
theorem joined_levels_isotopic [CompactSpace S] {P : Set S}
    (hu : Injective u) (hv : Injective v)
    (seam : ∀ x y : I × I, u x = v y ↔ x = y ∧ (x.1 = 0 ∨ x.1 = 1))
    (dis : Disjoint (range u ∪ range v) P)
    (bd : frontier (range u ∪ range v) ⊆ joinedLevel u v 0 ∪ joinedLevel u v 1)
    (a b : I) (ha : 0 < (a:ℝ)) (ha' : (a:ℝ) < 1)
    (hb : 0 < (b:ℝ)) (hb' : (b:ℝ) < 1) :
    CurveIsotopic P (joinedLevel u v a) (joinedLevel u v b) := by
  obtain ⟨e,he⟩ := annulus_from_rectangles u v hu hv seam
  rw [← he,← he]
  refine annulus_level_isotopic e dis ?_ a b ha ha' hb hb'
  intro x hx
  have hx' := bd hx
  rw [← he,← he] at hx'
  rcases hx' with ⟨z,hz⟩|⟨z,hz⟩
  · left
    rw [← show e (z,0) = x from Subtype.ext hz,e.symm_apply_apply]
  · right
    rw [← show e (z,1) = x from Subtype.ext hz,e.symm_apply_apply]


open Thurston.Sphere Pants
variable {A : Set Y}

private theorem open_pair {B : Set Y} {z : Y} (op : IsOpen B) (hz : z ∈ B) :
    B.Nontrivial := by
  apply Set.not_subsingleton_iff.mp
  intro h
  exact not_isOpen_singleton z ((h.eq_singleton_of_mem hz) ▸ op)

private def endCircle (e : Circle × I ≃ₜ A) (t : I) :
    Circle ≃ₜ ↥(annulusLevel e t) :=
  let f (z : Circle) := (e (z,t)).val
  have cf : Continuous f :=
    continuous_subtypeVal.comp (e.continuous.comp (continuous_id.prodMk continuous_const))
  have inj : Injective f := fun _ _ h => congrArg Prod.fst (e.injective (Subtype.ext h))
  (cf.isClosedEmbedding inj).isEmbedding.toHomeomorph

private theorem end_essential (e : Circle × I ≃ₜ A)
    {P : Set Y} (fin : P.Finite) (av : Disjoint A P)
    (he : EssentialCurve P (annulusLevel e 0)) :
    EssentialCurve P (annulusLevel e 1) := by
  let f := endCircle e 0
  let g := endCircle e 1
  let K (w : I × I) : Y := (e (Circle.exp (2*Real.pi*w.2.val - Real.pi),w.1)).val
  have ck : Continuous K :=
    continuous_subtypeVal.comp (e.continuous.comp
      ((Circle.exp.continuous.comp (by fun_prop)).prodMk continuous_fst))
  have free : Free P (walk f) (walk g) := by
    refine ⟨1,Or.inl rfl,⟨K,ck⟩,
      fun w => Set.disjoint_left.mp av (e _).property,?_,fun _ => rfl,?_⟩
    · intro t
      apply congrArg (fun z : Circle => (e (z,t)).val)
      exact Circle.exp_eq_exp.mpr ⟨-1,by norm_num; ring⟩
    · intro s
      rw [one_mul]
      rfl
  rw [← walk_range f] at he
  rw [← walk_range g]
  exact free.essential ⟨Homeomorph.refl _⟩ fin (walk_simple f) (walk_simple g) he

private theorem opposite_side {D : Set Y} {x : Y}
    (hd : Nonempty (D ≃ₜ Circle)) (_hx : x ∈ Dᶜ) :
    ∃ p ∈ Dᶜ, p ∉ side D x := by
  obtain ⟨a,ha,b,hb,h⟩ := separation_of_sphere (Homeomorph.refl Y) ∅ D hd
    (disjoint_empty D)
  by_contra! m
  apply h
  rw [← connectedComponentIn_eq (m a ha)]
  exact m b hb

/-- An interior point of the embedded annulus has a sphere neighbourhood
inside the annulus. Otherwise two nearby omitted points and two points
beyond the first boundary would make just the first boundary essential
relative to these four marks, contrary to free homotopy. -/
private theorem inner_point (e : Circle × I ≃ₜ A) (x : A)
    (hx0 : (e.symm x).2 ≠ 0) (hx1 : (e.symm x).2 ≠ 1) :
    x.val ∈ interior A := by
  let D := annulusLevel e 0
  let E := annulusLevel e 1
  have hd : Nonempty (D ≃ₜ Circle) := ⟨(endCircle e 0).symm⟩
  have he : Nonempty (E ≃ₜ Circle) := ⟨(endCircle e 1).symm⟩
  have sub (t : I) : annulusLevel e t ⊆ A := by
    rintro _ ⟨z,rfl⟩
    exact (e _).property
  have mem (y : A) (t : I) : y.val ∈ annulusLevel e t ↔ (e.symm y).2 = t := by
    constructor
    · rintro ⟨z,hz⟩
      rw [← show e (z,t) = y from Subtype.ext hz,e.symm_apply_apply]
    · intro h
      exact ⟨(e.symm y).1,by rw [← h]; exact congrArg Subtype.val (e.apply_symm_apply y)⟩
  have pre (t : I) (pr : IsPreconnected ({t}ᶜ : Set I))
      (ne : (e.symm x).2 ≠ t) :
      A \ annulusLevel e t ⊆ side (annulusLevel e t) x.val := by
    let F : Circle × I → Y := fun z => (e z).val
    have cf : Continuous F := continuous_subtypeVal.comp e.continuous
    have eq : A \ annulusLevel e t = F '' (univ ×ˢ ({t}ᶜ : Set I)) := by
      ext y
      constructor
      · rintro ⟨hy,no⟩
        let z : A := ⟨y,hy⟩
        exact ⟨e.symm z,⟨trivial,fun h => no ((mem z t).mpr h)⟩,
          congrArg Subtype.val (e.apply_symm_apply z)⟩
      · rintro ⟨z,hz,rfl⟩
        refine ⟨(e z).property,fun h => hz.2 ?_⟩
        have eq := (mem (e z) t).mp h
        rwa [e.symm_apply_apply] at eq
    have conn : IsPreconnected (A \ annulusLevel e t) :=
      eq ▸ (isPreconnected_univ.prod pr).image F cf.continuousOn
    exact conn.subset_connectedComponentIn ⟨x.property,fun h => ne ((mem x t).mp h)⟩
      (fun _ h => h.2)
  have dx : x.val ∈ Dᶜ := fun h => hx0 ((mem x 0).mp h)
  have ex : x.val ∈ Eᶜ := fun h => hx1 ((mem x 1).mp h)
  have dsub : A \ D ⊆ side D x.val := by
    apply pre 0 _ hx0
    rw [show ({0}ᶜ : Set I) = Ioi 0 from Set.ext fun t => by
      change t ≠ 0 ↔ 0 < t

      exact ⟨fun h => lt_of_le_of_ne (unitInterval.nonneg t) h.symm, fun h => h.ne'⟩]
    exact isPreconnected_Ioi
  have esub : A \ E ⊆ side E x.val := by
    apply pre 1 _ hx1
    rw [show ({1}ᶜ : Set I) = Iio 1 from Set.ext fun t => by
      change t ≠ 1 ↔ t < 1
      exact ⟨fun h => lt_of_le_of_ne (unitInterval.le_one t) h, fun h => h.ne⟩]
    exact isPreconnected_Iio
  have de : Disjoint D E := by
    apply Set.disjoint_left.mpr
    intro z a b
    let y : A := ⟨z,sub 0 a⟩
    exact zero_ne_one (((mem y 0).mp a).symm.trans ((mem y 1).mp b))
  obtain ⟨p,hp,out⟩ := opposite_side hd dx
  have far : Disjoint (side D p) A := by
    apply Set.disjoint_left.mpr
    intro z hz az
    exact out ((same hz (dsub ⟨az,side_sub p D hz⟩)) ▸ mem_connectedComponentIn hp)
  obtain ⟨inc,inc'⟩ := outside_of_circle hd de hp (far.mono_right (sub 1))
  let z := (endCircle e 0) 1
  have sameE : side E p = side E x.val :=
    same (inc' z.property) (esub ⟨sub 0 z.property,disjoint_left.mp de z.property⟩)
  rw [sameE] at inc
  have op : IsOpen (side D x.val ∩ side E x.val) :=
    (open_side_of_circle hd _).inter (open_side_of_circle he _)
  have cl : IsClosed A := (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (op.mem_nhds ⟨mem_connectedComponentIn dx,mem_connectedComponentIn ex⟩) ?_)
  intro y hy
  by_contra ny
  obtain ⟨a,ha,b,hb,ab⟩ := open_pair (op.inter cl.isOpen_compl) (z := y) ⟨hy,ny⟩
  obtain ⟨c,hc,d,hd',cd⟩ := open_pair (open_side_of_circle hd p) (mem_connectedComponentIn hp)
  let P : Set Y := {a,b,c,d}
  have fin : P.Finite := by simp [P]
  have inside : P ⊆ side E x.val \ A := by
    intro w hw
    simp only [P,mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨ha.1.2,ha.2⟩
    · exact ⟨hb.1.2,hb.2⟩
    · exact ⟨inc hc,disjoint_left.mp far hc⟩
    · exact ⟨inc hd',disjoint_left.mp far hd'⟩
  have av : Disjoint A P := disjoint_right.mpr (fun _ m => (inside m).2)
  have ess : EssentialCurve P D := by
    refine ⟨hd,av.mono_left (sub 0),?_⟩
    intro w hw
    by_cases h : w ∈ side D x.val
    · rw [← connectedComponentIn_eq h]
      exact ⟨a,by simp [P],b,by simp [P],ab,ha.1.1,hb.1.1⟩
    · have q := two_of_circle hd dx hp hw out h
      rw [← connectedComponentIn_eq q]
      exact ⟨c,by simp [P],d,by simp [P],cd,hc,hd'⟩
  have ess' := end_essential e fin av ess
  obtain ⟨w,⟨hw,nw⟩,_⟩ := cluster_size ess' (show a ∈ P by simp [P])
  apply nw
  change w ∈ connectedComponentIn Eᶜ a
  rw [← connectedComponentIn_eq (inside (show a ∈ P by simp [P])).1]
  exact (inside hw).1


omit [T2Space S] in
/-- An embedded closed annulus on a topological sphere has ambient
frontier contained in its two end circles. This is proved directly from
Jordan separation and essentiality invariance, without invoking a general
invariance-of-domain or annulus theorem. -/
theorem sphere_annulus_frontier {B : Set S} (sphere : S ≃ₜ Y)
    (e : Circle × I ≃ₜ B) (x : B) (hx : x.val ∈ frontier B) :
    (e.symm x).2 = 0 ∨ (e.symm x).2 = 1 := by
  let f := sphere.image B
  let e' := e.trans f
  have eq : e'.symm (f x) = e.symm x := by
    change e.symm (f.symm (f x)) = _
    rw [f.symm_apply_apply]
  have fx : (f x).val ∈ frontier (sphere '' B) := by
    rw [← sphere.image_frontier]
    exact ⟨_,hx,rfl⟩
  rw [← eq]
  by_contra! bad
  exact fx.2 (inner_point e' (f x) bad.1 bad.2)

/-- Rel-marked isotopy of the joined interior levels of two rectangles
on a sphere. No frontier or openness assumption is needed. -/
theorem sphere_joined_levels_isotopic {P : Set S} (sphere : S ≃ₜ Y)
    (hu : Injective u) (hv : Injective v)
    (seam : ∀ x y : I × I, u x = v y ↔ x = y ∧ (x.1 = 0 ∨ x.1 = 1))
    (dis : Disjoint (range u ∪ range v) P)
    (a b : I) (ha : 0 < (a:ℝ)) (ha' : (a:ℝ) < 1)
    (hb : 0 < (b:ℝ)) (hb' : (b:ℝ) < 1) :
    CurveIsotopic P (joinedLevel u v a) (joinedLevel u v b) := by
  let := sphere.symm.compactSpace
  obtain ⟨e,he⟩ := annulus_from_rectangles u v hu hv seam
  rw [← he,← he]
  exact annulus_level_isotopic e dis (sphere_annulus_frontier sphere e) a b ha ha' hb hb'

end Surface.Annulus
end
