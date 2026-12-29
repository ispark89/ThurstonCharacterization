/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.RiemannSurfaces.Flat.FlatPartition
public import Foundations.RiemannSurfaces.Flat.ConeFan

@[expose] public section
/-! # A finite dissection on the covering surface, including interior zeros

All lengths and local coordinate identities refer to the downstairs
quadratic differential. The covering need not have finite total area.
-/
open Complex Set Topology Filter Surface Surface.FiniteType
open scoped Manifold ContDiff
noncomputable section
namespace RiemannSurface.Flat.Mesh
variable {X Y : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Set X} [TopologicalSpace Y] [T2Space Y]
  {q : QuadraticDifferential P} {π : Y → X}

/-- An embedded closed Euclidean rectangle, with an allowed cone
vertex at the lower left. The sign records a possible quarter turn. -/
structure Face (q : QuadraticDifferential P) (π : Y → X) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a < b
  cd : c < d
  f : ℂ → Y
  ct : ContinuousOn f (closure (box a b c d))
  inj : InjOn f (closure (box a b c d))
  sign : ℂ
  sq : sign ^ 2 = 1
  flat : ∀ z ∈ box a b c d, ∃ e : Coordinate X,
    π (f z) ∈ e.val.source ∧ DifferentiableAt ℂ (e.val ∘ π ∘ f) z ∧
      q.coeff e (e.val (π (f z))) * deriv (e.val ∘ π ∘ f) z ^ 2 = sign
  zero_corner : ∀ z ∈ closure (box a b c d), π (f z) ∈ unmarkedZeros q →
    z.re = a ∧ z.im = c

def Face.region (R : Face q π) := R.f '' box R.a R.b R.c R.d

omit [T2Space X] [T2Space Y] in
theorem Patch.face (R : Patch q π) : ∃ B : Face q π, R.region = B.region := by
  refine ⟨⟨R.a,R.b,R.c,R.d,R.ab,R.cd,R.f,R.ct.mono R.sub,
    fun _ h _ k e => R.inj (R.sub h) (R.sub k) (congrArg π e),1,one_pow _,?_,
      fun z hz hs => (R.nat.avoids_singularSet (R.sub hz) (Or.inr hs)).elim⟩,rfl⟩
  intro z hz
  let e : Coordinate X := ⟨chartAt ℂ (π (R.f z)),chart_mem_atlas _ _⟩
  have he : π (R.f z) ∈ e.val.source := mem_chart_source _ _
  exact ⟨e,he,(analyticAt_chart_comp R.op R.nat.hol (R.inside hz) e he).differentiableAt,
    R.nat.unit _ (R.inside hz) e he⟩

def Dissected (q : QuadraticDifferential P) (π : Y → X) (U : Set Y) : Prop :=
  ∃ S : Set (Set Y), S.Finite ∧
    (∀ B ∈ S, B ⊆ U ∧ ∃ R : Face q π, B = R.region) ∧
    (∀ B ∈ S, ∀ C ∈ S, ∀ z ∈ B, z ∈ C → B = C) ∧ U ⊆ closure (⋃₀ S) ∧
    ∀ y ∈ U, π y ∈ unmarkedZeros q → ∃ g : Fin 4 → Set Y, Function.Injective g ∧
      ∀ i, g i ∈ S ∧ y ∈ closure (g i)

omit [T2Space X] in
theorem Rectangles.dissect {U : Set Y} (h : Rectangles q π U) : Dissected q π U := by
  obtain ⟨S,f,mem,dj,co⟩ := h
  refine ⟨S,f,?_,dj,co,?_⟩
  case refine_2 =>
    intro y hy hs
    have cy := co hy
    let := f.fintype
    rw [sUnion_eq_iUnion,closure_iUnion_of_finite] at cy
    obtain ⟨j,hj⟩ := mem_iUnion.mp cy
    obtain ⟨_,R,e⟩ := mem j j.property
    change y ∈ closure j.val at hj
    rw [e,R.closure_region] at hj
    obtain ⟨z,hz,rfl⟩ := hj
    exact (R.nat.avoids_singularSet (R.sub hz) (Or.inr hs)).elim
  intro B hb
  obtain ⟨inc,R,rfl⟩ := mem B hb
  exact ⟨inc,R.face⟩

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) ω X] [T2Space Y] in
theorem Dissected.join {U K : Set Y} (s : Dissected q π K)
    (r : Dissected q π (U \ K)) (sub : K ⊆ U) : Dissected q π U := by
  obtain ⟨S,fs,ps,ds,cs,ms⟩ := s
  obtain ⟨T,ft,pt,dt,ct,mt⟩ := r
  refine ⟨S ∪ T,fs.union ft,?_,?_,?_,?_⟩
  · rintro B (h|h)
    · exact ⟨(ps B h).1.trans sub,(ps B h).2⟩
    · exact ⟨(pt B h).1.trans sdiff_subset,(pt B h).2⟩
  · rintro B (h|h) C (k|k) z hz hzc
    · exact ds B h C k z hz hzc
    · exact ((pt C k).1 hzc).2 ((ps B h).1 hz) |>.elim
    · exact ((pt B h).1 hz).2 ((ps C k).1 hzc) |>.elim
    · exact dt B h C k z hz hzc
  · rw [sUnion_union,closure_union]
    intro x hx
    by_cases h : x ∈ K
    · exact Or.inl (cs h)
    · exact Or.inr (ct ⟨hx,h⟩)

  · intro y hy hs
    by_cases h : y ∈ K
    · obtain ⟨g,ig,hg⟩ := ms y h hs
      exact ⟨g,ig,fun i => ⟨Or.inl (hg i).1,(hg i).2⟩⟩
    · obtain ⟨g,ig,hg⟩ := mt y ⟨hy,h⟩ hs
      exact ⟨g,ig,fun i => ⟨Or.inr (hg i).1,(hg i).2⟩⟩

open ConeFan

theorem lifted_cutout (loc : IsLocalHomeomorph π)
    (closed : (Presentation.charts X).ClosedLeaves q) {U : Set Y} (uo : IsOpen U)
    {p : Y} (pu : p ∈ U) (hp : π p ∉ P) :
    ∃ K ⊆ U, IsCompact K ∧ p ∈ interior K ∧ Aligned q π (frontier K) ∧
      Dissected q π K := by
  classical
  obtain ⟨e,ep,eq⟩ := loc p
  subst π
  obtain ⟨H,hc,sub,pe,bd,L,r,rp,rR,repr⟩ := square_cutout q closed hp
    (e '' (U ∩ e.source)) (e.image_mem_nhds ep ((uo.inter e.open_source).mem_nhds ⟨pu,ep⟩))
  have ht : H ⊆ e.target := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := sub hz
    exact e.map_source hw.2
  let K := e.symm '' H
  have kc : IsCompact K := hc.image_of_continuousOn (e.symm.continuousOn.mono ht)
  have ku : K ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := sub hz
    rw [e.left_inv hw.2]; exact hw.1
  have front : MapsTo e (frontier K) (frontier H) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := show y ∈ K from kc.isClosed.closure_eq ▸ hy.1
    rw [e.right_inv (ht hz)]
    refine ⟨subset_closure hz,fun h => hy.2 ?_⟩
    exact mem_interior_iff_mem_nhds.mpr
      (e.symm.image_mem_nhds (ht hz) (mem_interior_iff_mem_nhds.mp h))
  have pk : p ∈ interior K := by
    have h := e.symm.image_mem_nhds (e.map_source ep) (mem_interior_iff_mem_nhds.mp pe)
    rw [e.left_inv ep] at h
    exact mem_interior_iff_mem_nhds.mpr h
  refine ⟨K,ku,kc,pk,?_,?_⟩
  · intro D g od cg ng z hz
    exact (bd od ng z hz).mono (fun w hw h => hw (front h))
  let J := Fin (2*(L.order+2))
  let F (j : J) := e.symm ∘ L.g j
  let O := box 0 r 0 r
  have cls : closure O = square r := box_closure rp rp
  have Rsub : closure O ⊆ triangle L.R := by rw [cls]; exact square_subset_triangle rR
  have tar (j : J) : MapsTo (L.g j) (closure O) e.target := by
    intro z hz
    apply ht
    rw [repr]
    exact mem_iUnion.mpr ⟨j,z,cls ▸ hz,rfl⟩
  have cf (j : J) : ContinuousOn (F j) (closure O) :=
    e.symm.continuousOn.comp ((L.ct j).mono Rsub) (tar j)
  have pf (j : J) (z : ℂ) (hz : z ∈ closure O) : e (F j z) = L.g j z :=
    e.right_inv (tar j hz)
  let A (j : J) := F j '' O
  have apex (j : J) (z : ℂ) (hz : z ∈ closure O)
      (hs : e (F j z) ∈ unmarkedZeros q) : z = 0 := by
    rw [pf j z hz] at hs
    by_contra ne
    have hu := (L.pullback j z (Rsub hz) ne).2
    rw [unmarkedZeros_coeff_zero q hs L.e (L.src j (Rsub hz)),zero_mul] at hu
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hu.symm
  refine ⟨range A,finite_range _,?_,?_,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    constructor
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨_,by rw [repr]; exact mem_iUnion.mpr ⟨j,z,cls ▸ (subset_closure hz),rfl⟩,rfl⟩
    · refine ⟨⟨0,r,0,r,rp,rp,F j,cf j,?_,(-1:ℂ)^j.val,?_,?_,?_⟩,rfl⟩
      · intro z hz w hw h
        exact L.inj j (Rsub hz) (Rsub hw) ((pf j z hz).symm.trans ((congrArg e h).trans (pf j w hw)))
      · rw [← pow_mul,mul_comm,pow_mul]; norm_num
      · intro z hz
        have zz : z ≠ 0 := by
          intro h
          have t := hz.1
          simp [h] at t
        have near : (L.e.val ∘ e ∘ F j) =ᶠ[𝓝 z] (L.e.val ∘ L.g j) := by
          filter_upwards [(box_open 0 r 0 r).mem_nhds hz] with w hw
          exact congrArg L.e.val (pf j w (subset_closure hw))
        obtain ⟨diff,unit⟩ := L.pullback j z (Rsub (subset_closure hz)) zz
        refine ⟨L.e,?_,diff.congr_of_eventuallyEq near,?_⟩
        · rw [pf j z (subset_closure hz)]
          exact L.src j (Rsub (subset_closure hz))
        · rw [near.deriv_eq,pf j z (subset_closure hz)]
          exact unit
      · intro z hz hs
        rw [apex j z hz hs]
        exact ⟨rfl,rfl⟩
  · rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ _ ⟨z,hz,rfl⟩ ⟨w,hw,e'⟩
    have m := (pf j z (subset_closure hz)).symm.trans
      ((congrArg e e'.symm).trans (pf k w (subset_closure hw)))
    exact congrArg A (L.disjoint j k z w (Rsub (subset_closure hz)) (Rsub (subset_closure hw))
      hz.1 hz.2.2.1 m).1
  · rintro _ ⟨y,hy,rfl⟩
    rw [repr] at hy
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hy
    refine closure_mono (subset_sUnion_of_mem (mem_range_self (f := A) j))
      ((cf j).image_closure ?_)
    exact ⟨z,cls.symm ▸ hz,rfl⟩

  · intro y hy hs
    have z0 : (0:ℂ) ∈ closure O := by
      rw [cls]
      exact ⟨⟨le_rfl,rp.le⟩,⟨le_rfl,rp.le⟩⟩
    have center (j : J) : F j 0 = p := by
      change e.symm (L.g j 0) = p
      rw [L.apex,e.left_inv ep]
    have ye : y = p := by
      obtain ⟨x,hx,rfl⟩ := hy
      rw [repr] at hx
      obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hx
      change F j z = p
      rw [apex j z (cls.symm ▸ hz) hs,center]
    let lift : Fin 4 → J := fun i => ⟨i.val,by omega⟩
    refine ⟨A ∘ lift,?_,fun i => ⟨mem_range_self _,(cf (lift i)).image_closure
      ⟨0,z0,(center _).trans ye.symm⟩⟩⟩
    intro i k hik
    let v : ℂ := ⟨r/2,r/2⟩
    have hv : v ∈ O := ⟨by change 0 < r/2; linarith,by change r/2 < r; linarith,
      by change 0 < r/2; linarith,by change r/2 < r; linarith⟩
    have hk : F (lift i) v ∈ A (lift k) := by
      change F (lift i) v ∈ (A ∘ lift) k
      rw [← hik]; exact mem_image_of_mem _ hv
    obtain ⟨w,hw,eqw⟩ := hk
    have hid := (pf (lift i) v (subset_closure hv)).symm.trans
      ((congrArg e eqw.symm).trans (pf (lift k) w (subset_closure hw)))
    have ik := (L.disjoint _ _ v w (Rsub (subset_closure hv)) (Rsub (subset_closure hw))
      hv.1 hv.2.2.1 hid).1
    exact Fin.ext (congrArg (fun x : J => x.val) ik)

omit [T2Space Y] [T2Space X] in
/-- Finiteness of the lifted zeros over a compact set avoiding marks.
This uses isolated zeros near singular points, and a unit development
to exclude any zeros locally at regular points. -/
theorem compact_singular_finite (loc : IsLocalHomeomorph π)
    (closed : (Presentation.charts X).ClosedLeaves q)
    {K : Set Y} (kc : IsCompact K) (avoid : ∀ y ∈ K, π y ∉ P) :
    (K ∩ π ⁻¹' singularSet q).Finite := by
  classical
  let S := K ∩ π ⁻¹' singularSet q
  let W := fun y : Y => {z | z ∈ S → z = y}
  have nb (y : Y) (hy : y ∈ K) : W y ∈ 𝓝 y := by
    by_cases sing : π y ∈ singularSet q
    · obtain ⟨U,uo,eq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
        (unmarkedZeros_discrete q closed) _ (sing.resolve_left (avoid y hy))
      have yu : π y ∈ U := (show π y ∈ U ∩ unmarkedZeros q by rw [eq]; exact mem_singleton _).1
      obtain ⟨D,od,yd,inj⟩ := loc.isLocallyInjective y
      apply mem_of_superset ((od.inter (uo.preimage loc.continuous)).mem_nhds ⟨yd,yu⟩)
      intro z hz zs
      have l : π z ∈ U ∩ unmarkedZeros q :=
        ⟨hz.2,(show π z ∈ singularSet q from zs.2).resolve_left (avoid z zs.1)⟩
      rw [eq] at l
      exact inj hz.1 yd l
    · obtain ⟨R,ry⟩ := exists_patch loc sing
      apply mem_of_superset (R.open_region.mem_nhds ry)
      rintro _ ⟨z,hz,rfl⟩ h
      exact (R.nat.avoids_singularSet (R.inside hz) h.2).elim
  obtain ⟨s,_,cov⟩ := kc.elim_nhds_subcover W nb
  apply s.finite_toSet.subset
  intro y hy
  obtain ⟨z,hz⟩ := mem_iUnion.mp (cov hy.1)
  obtain ⟨h,eq⟩ := mem_iUnion.mp hz
  exact (eq hy).symm ▸ h

/-- Dissect a relatively compact open rectilinear region, allowing
arbitrarily many interior zeros. Singularities and marked points on
the frontier are excluded, as for a regular returning arc. -/
theorem singular_dissection (loc : IsLocalHomeomorph π)
    (closed : (Presentation.charts X).ClosedLeaves q)
    {U : Set Y} (uo : IsOpen U) (kc : IsCompact (closure U))
    (bd : Aligned q π (frontier U)) (avoid : ∀ y ∈ closure U, π y ∉ P)
    (reg : ∀ y ∈ frontier U, π y ∉ singularSet q) : Dissected q π U := by
  classical
  have aux (S : Set Y) (fin : S.Finite) (V : Set Y) (vo : IsOpen V)
      (vc : IsCompact (closure V)) (vb : Aligned q π (frontier V))
      (av : ∀ y ∈ closure V, π y ∉ P)
      (vr : ∀ y ∈ frontier V, π y ∉ singularSet q)
      (bound : closure V ∩ π ⁻¹' singularSet q ⊆ S) : Dissected q π V := by
    induction S, fin using Set.Finite.induction_on generalizing V with
    | empty =>
      exact (regular_rectangles loc vo vc vb (fun y hy hs => bound ⟨hy,hs⟩)).dissect
    | @insert p S ps _ ih =>
      by_cases hp : p ∈ closure V ∩ π ⁻¹' singularSet q
      · have pv : p ∈ V := by
          by_contra h
          exact vr p ⟨hp.1,fun hi => h (interior_subset hi)⟩ hp.2
        let N := V \ S
        have fn : S.Finite := by assumption
        have no : IsOpen N := vo.sdiff fn.isClosed
        obtain ⟨K,kn,cK,pk,hK,dK⟩ := lifted_cutout loc closed no (show p ∈ N from ⟨pv,ps⟩) (av p hp.1)
        let W := V \ K
        have sub : closure W ⊆ closure V := closure_mono sdiff_subset
        have out : closure W ⊆ (interior K)ᶜ :=
          closure_minimal (fun y h hi => h.2 (interior_subset hi)) isOpen_interior.isClosed_compl
        have bnd : closure W ∩ π ⁻¹' singularSet q ⊆ S := by
          intro y hy
          rcases bound ⟨sub hy.1,hy.2⟩ with e|h
          · have ey : y = p := e
            exact (out hy.1 (ey.symm ▸ pk)).elim
          · exact h
        apply Dissected.join dK _ (kn.trans sdiff_subset)
        apply ih W (vo.sdiff cK.isClosed) (vc.of_isClosed_subset isClosed_closure sub)
          (by have h : Aligned q π (frontier (V \ closure K)) := vb.minus_frontier hK; rw [cK.isClosed.closure_eq] at h; exact @h)
          (fun y hy => av y (sub hy)) _ bnd
        intro y hy sy
        have ys := bnd ⟨hy.1,sy⟩
        have vy : y ∈ V := by
          by_contra h
          exact vr y ⟨sub hy.1,fun hi => h (interior_subset hi)⟩ sy
        exact hy.2 ((vo.sdiff cK.isClosed).interior_eq.symm ▸
          (show y ∈ W from ⟨vy,fun ky => (kn ky).2 ys⟩))
      · apply ih V vo vc vb av vr
        intro y hy
        exact (bound hy).resolve_left (fun e => hp (e ▸ hy))
  exact aux _ (compact_singular_finite loc closed kc avoid) U uo kc bd avoid reg (Subset.refl _)

end RiemannSurface.Flat.Mesh
