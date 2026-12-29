/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.CutComponents

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {B : Set X} {p x : X}

def coneMap (C : ConeCoordinate q p) := C.ζ ∘ C.e.val

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem cone_open (C : ConeCoordinate q p) (h : x ∈ C.surfaceDomain) :
    𝓝 (coneMap C x) ≤ map (coneMap C) (𝓝 x) := by
  unfold coneMap
  rw [← Filter.map_map,C.e.val.map_nhds_eq h.1]
  rcases (C.an _ h.2).eventually_constant_or_nhds_le_map_nhds with ev|ev
  · exfalso
    apply infinite_of_mem_nhds (C.e.val x) _ (finite_singleton (C.e.val x))
    filter_upwards [ev,C.op.mem_nhds h.2] with z hz zv
    exact C.inj zv h.2 hz
  exact ev

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem cone_cont (C : ConeCoordinate q p) :
    ContinuousOn (coneMap C) C.surfaceDomain :=
  C.an.continuousOn.comp (C.e.val.continuousOn.mono inter_subset_left) (fun _ h => h.2)

omit [T2Space X] in
theorem radial_plaque (C : ConeCoordinate q p) (src : x ∈ C.surfaceDomain)
    (ne : x ≠ p) (reg : x ∉ singularSet q) (sat : HorizontalSaturated q B)
    (xb : x ∈ B) (h : altitude C x = 0) :
    ∀ᶠ y in 𝓝 x, altitude C y = 0 → y ∈ B := by
  obtain ⟨_,V,_,g,_,vo,_,v0,_,g0,_,_,_,_,_,ng,_⟩ := regular_local_development reg
  subst x
  obtain ⟨c,hc⟩ := cone_germ C vo ng v0 src ne
  obtain ⟨r,rp,b⟩ := Metric.isOpen_iff.mp vo _ v0
  rw [← ng.map_nhds vo v0,Filter.eventually_map]
  filter_upwards [hc,Metric.ball_mem_nhds (0:ℂ) rp] with w hw wb hw0
  unfold altitude at h hw0
  rw [hc.self_of_nhds,square_alt,sub_im] at h
  rw [hw,square_alt,sub_im] at hw0
  have a : (0:ℂ).im - c.im = 0 := by nlinarith
  have d : w.im - c.im = 0 := by nlinarith
  exact sat vo ng (by linarith) (((convex_ball _ _).segment_subset
    (Metric.mem_ball_self rp) wb).trans b) xb

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem ray_altitude (C : ConeCoordinate q p) {u : ℂ} (hu : u^C.n = 1)
    {t : ℝ} (ht : 0 < t) (eq : coneMap C x = t*u) : altitude C x = 0 := by
  have e : C.squaredCoord x = ((t^C.n : ℝ):ℂ) := by
    change (coneMap C x)^C.n = _
    rw [eq,mul_pow,hu,mul_one,ofReal_pow]
  unfold altitude
  rw [e,ofReal_re,norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos ht C.n),sub_self]

omit [T2Space X] in
theorem ray_constant (C : ConeCoordinate q p) (sat : HorizontalSaturated q B)
    (bc : IsClosed B) {L : Set X} (lc : IsCompact L) (src : L ⊆ C.surfaceDomain)
    (reg : ∀ x ∈ L, x ≠ p → x ∉ singularSet q)
    {r : ℝ} (inside : ∀ x ∈ L, ‖C.squaredCoord x‖ < r → L ∈ 𝓝 x)
    {u : ℂ} (hu : u^C.n = 1) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (sr : s^C.n < r) (tr : t^C.n < r) :
    (s:ℂ)*u ∈ coneMap C '' (L ∩ B) ↔ (t:ℂ)*u ∈ coneMap C '' (L ∩ B) := by
  let G := coneMap C '' (L ∩ B)
  let f := fun v : ℝ => (v:ℂ)*u
  have cf : Continuous f := by unfold f; fun_prop
  have gc : IsClosed G := ((lc.inter_right bc).image_of_continuousOn
    ((cone_cont C).mono (inter_subset_left.trans src))).isClosed
  have loc (v : ℝ) (hv : v ∈ segment ℝ s t) :
      ∀ᶠ w in 𝓝[segment ℝ s t] v, f v ∈ G ↔ f w ∈ G := by
    have vp : 0 < v := (convex_Ioi (0:ℝ)).segment_subset hs ht hv
    have vr : v^C.n < r := by
      rw [segment_eq_uIcc] at hv
      rcases le_total s t with h|h
      · rw [uIcc_of_le h] at hv
        exact lt_of_le_of_lt (pow_le_pow_left₀ vp.le hv.2 _) tr
      rw [uIcc_of_ge h] at hv
      exact lt_of_le_of_lt (pow_le_pow_left₀ vp.le hv.2 _) sr
    by_cases hit : f v ∈ G
    case neg =>
      filter_upwards [mem_nhdsWithin_of_mem_nhds (cf.continuousAt
        (gc.isOpen_compl.mem_nhds hit))] with w hw
      exact iff_of_false hit hw
    obtain ⟨y,⟨yl,yb⟩,eq⟩ := hit
    have e : C.squaredCoord y = ((v^C.n : ℝ):ℂ) := by
      change (coneMap C y)^C.n = _
      rw [eq]; unfold f; rw [mul_pow,hu,mul_one,ofReal_pow]
    have yn : y ≠ p := by
      intro he
      rw [he,C.squaredCoord_zero] at e
      exact (pow_pos vp C.n).ne (by exact_mod_cast e)
    have n := inside y yl (by simpa [e,abs_of_pos vp] using vr)
    have a := radial_plaque C (src yl) yn (reg y yl yn) sat yb (ray_altitude C hu vp eq)
    have m : coneMap C '' (L ∩ {z | altitude C z = 0 → z ∈ B}) ∈ 𝓝 (f v) := by
      rw [← eq]
      apply cone_open C (src yl)
      exact Filter.image_mem_map (inter_mem n a)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (cf.continuousAt m),
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds vp)] with w hw wp
    obtain ⟨z,⟨zl,za⟩,ze⟩ := hw
    exact iff_of_true ⟨y,⟨yl,yb⟩,eq⟩ ⟨z,⟨zl,za (ray_altitude C hu wp ze)⟩,ze⟩
  exact (convex_segment s t).isPreconnected.induction₂ (fun v w => f v ∈ G ↔ f w ∈ G)
    loc (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (left_mem_segment ℝ s t) (right_mem_segment ℝ s t)

/-- Exact local star in the injective cone coordinate, including the
apex. Each edge is a full positive radial interval in a root direction. -/
theorem BoxCover.prong_star [CompactSpace X] [ConnectedSpace X]
    {W : Set X} (cover : BoxCover q J W) (cl : IsClosed J)
    (ends : (J \ interior (closure W)).Finite)
    (nz : ∃ x, x ∉ q.zeroLocus) (ps : p ∈ singularSet q)
    (pb : p ∈ frontier (closure W)) (C : ConeCoordinate q p) :
    ∃ (N : Set X) (r : ℝ) (T : Set ℂ), N ∈ 𝓝 p ∧ N ⊆ C.surfaceDomain ∧
      0 < r ∧ T.Finite ∧ (∀ u ∈ T, u^C.n = 1) ∧
      coneMap C '' (N ∩ frontier (closure W)) =
        insert 0 {z : ℂ | ∃ u ∈ T, ∃ t : ℝ, 0 < t ∧ t^C.n < r ∧ z = t*u} := by
  let B := frontier (closure W)
  obtain ⟨O,os,oo,po⟩ := mem_nhds_iff.mp
    ((cover.radial cl ends nz ps C).and
      (((singularSet_finite nz).sdiff (t := {p})).isClosed.isOpen_compl.eventually_mem
        (show p ∈ (singularSet q \ {p})ᶜ by simp)))
  obtain ⟨U,L,uo,pu,lc,ul,src,lo,r,rp,b⟩ := C.compact_neighborhood oo po
  let N := L ∩ {y | ‖C.squaredCoord y‖ < r}
  have n : N ∈ 𝓝 p := inter_mem (mem_of_superset (uo.mem_nhds pu) ul)
    ((C.squaredCoord_continuousOn.norm.continuousAt
      (C.surfaceDomain_open.mem_nhds C.surfaceDomain_mem))
      (gt_mem_nhds (by simpa [C.squaredCoord_zero])))
  let T := {u : ℂ | u^C.n = 1 ∧ ∃ s : ℝ, 0 < s ∧ s^C.n < r ∧
    (s:ℂ)*u ∈ coneMap C '' (L ∩ B)}
  have ft : T.Finite := (horizontal_section_finite C.n C.pos 1).subset
    fun u hu => by simpa using hu.1
  refine ⟨N,r,T,n,inter_subset_left.trans src,rp,ft,fun _ h => h.1,?_⟩
  apply subset_antisymm
  · rintro _ ⟨y,⟨⟨yl,yr⟩,yb⟩,rfl⟩
    by_cases e : y = p
    · exact Or.inl (by simp [e,coneMap,C.zero])
    right
    have alt := (os (lo yl)).1 yb
    let z := coneMap C y
    have zp : z ≠ 0 := by
      intro h; exact e (C.surfaceCoord_inj (src yl) C.surfaceDomain_mem (h.trans C.zero.symm))
    have re : ‖C.squaredCoord y‖ = (C.squaredCoord y).re := sub_eq_zero.mp alt
    have eq : z^C.n = ((‖z‖^C.n : ℝ):ℂ) := by
      rw [← norm_pow]
      change C.squaredCoord y = ((‖C.squaredCoord y‖:ℝ):ℂ)
      apply Complex.ext
      · exact re.symm
      · rw [ofReal_im]
        have h := Complex.sq_norm_sub_sq_re (C.squaredCoord y)
        rw [re] at h; nlinarith
    have small : ‖z‖^C.n < r := by rw [← norm_pow]; exact yr
    have pos := norm_pos_iff.mpr zp
    have nn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    have dir : (z/(‖z‖:ℂ))^C.n = 1 := by
      rw [div_pow,eq,ofReal_pow,div_self (pow_ne_zero _ nn)]
    have idz : z = (‖z‖:ℂ)*(z/(‖z‖:ℂ)) := by field_simp
    exact ⟨_,⟨dir,‖z‖,pos,small,y,⟨yl,yb⟩,idz⟩,‖z‖,pos,small,idz⟩
  · rintro z (hz|⟨u,⟨hu,s,sp,sr,hit⟩,t,tp,tr,rfl⟩)
    · exact ⟨p,⟨mem_of_mem_nhds n,pb⟩,by rw [hz]; exact C.zero⟩
    have reg : ∀ y ∈ L, y ≠ p → y ∉ singularSet q :=
      fun y yl ne h => (os (lo yl)).2 ⟨h,ne⟩
    have inside : ∀ y ∈ L, ‖C.squaredCoord y‖ < r → L ∈ 𝓝 y := by
      intro y yl h
      exact mem_of_superset (uo.mem_nhds (by
        by_contra bad; exact h.not_ge (b y ⟨yl,bad⟩))) ul
    obtain ⟨y,⟨yl,yb⟩,eq⟩ := (ray_constant C (cover.saturated cl ends) isClosed_frontier
      lc src reg inside hu sp tp sr tr).mp hit
    refine ⟨y,⟨⟨yl,?_⟩,yb⟩,eq⟩
    change ‖(coneMap C y)^C.n‖ < r
    rw [eq,mul_pow,hu,mul_one]
    simpa [abs_of_pos tp] using tr

end Teichmuller.Hubbard
