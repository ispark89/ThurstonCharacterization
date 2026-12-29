/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.SaddleEnds
public import Foundations.TeichmullerSpaces.Hubbard.ProngGraph

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {L : Set X} {p : X} [CompactSpace X] [ConnectedSpace X] [SecondCountableTopology X]

theorem cut_altitudes (nz : ∃ x, x ∉ q.zeroLocus) (C : ConeCoordinate q p)
    (kc : IsCompact L) (src : L ⊆ C.surfaceDomain)
    (bd : L ⊆ cutSet q) (reg : Disjoint L (singularSet q))
    (ps : p ∈ singularSet q) : (altitude C '' L).Finite := by
  refine kc.induction_on (p := fun A => (altitude C '' A).Finite) (by simp)
    (fun _ _ sub h => h.subset (image_mono sub)) ?_ ?_
  · intro A B a b
    rw [image_union]; exact a.union b
  intro x hx
  have xr := disjoint_left.mp reg hx
  obtain ⟨_,V,_,g,_,vo,_,v0,_,g0,_,_,_,_,_,ng,_⟩ := regular_local_development xr
  subst x
  obtain ⟨c,hc⟩ := cone_germ C vo ng v0 (src hx) (fun e => xr (e.symm ▸ ps))
  refine ⟨altitude C ⁻¹' {altitude C (g 0)},?_,
    (finite_singleton _).subset (image_preimage_subset _ _)⟩
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨{x | x ∈ L → altitude C x = altitude C (g 0)},?_,fun _ h => h.1 h.2⟩
  rw [← ng.map_nhds vo v0,Filter.mem_map]
  filter_upwards [hc,cut_level nz vo ng v0] with w hw lev
  intro wl
  unfold altitude
  rw [hw,hc.self_of_nhds,square_alt,square_alt,sub_im,lev (bd wl),sub_im]


theorem cut_radial
    (nz : ∃ x, x ∉ q.zeroLocus) (ps : p ∈ singularSet q) (C : ConeCoordinate q p) :
    ∀ᶠ x in 𝓝 p, x ∈ cutSet q → altitude C x = 0 := by
  obtain ⟨L,r,rp,lp,lc,src,reg,inside⟩ := cone_cutoff nz C
  let K := L ∩ (fun x => ‖C.squaredCoord x‖) ⁻¹' {r} ∩ cutSet q
  have kc : IsCompact K := (lc.of_isClosed_subset
    ((C.squaredCoord_continuousOn.norm.mono src).preimage_isClosed_of_isClosed
      lc.isClosed (isClosed_singleton (x := r))) inter_subset_left).inter_right (cutSet_closed nz)
  have off : Disjoint K (singularSet q) := by
    apply disjoint_left.mpr
    rintro x ⟨⟨xl,xe⟩,_⟩
    apply reg x xl
    change ‖C.squaredCoord x‖ = r at xe
    intro h
    rw [h,C.squaredCoord_zero,norm_zero] at xe
    exact rp.ne xe
  have fin := cut_altitudes nz C kc
    (inter_subset_left.trans (inter_subset_left.trans src)) inter_subset_right off ps
  have zero : altitude C p = 0 := by simp [altitude,C.squaredCoord_zero]
  have n := (altitude_cont C).continuousAt (C.surfaceDomain_open.mem_nhds C.surfaceDomain_mem)
  have small := C.squaredCoord_continuousOn.norm.continuousAt
    (C.surfaceDomain_open.mem_nhds C.surfaceDomain_mem)
  filter_upwards [lp,small (gt_mem_nhds (show ‖C.squaredCoord p‖ < r by simpa [C.squaredCoord_zero])),
    n ((fin.sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds (by simp [zero]))] with x xl xr out bd
  by_cases e : x = p
  · exact e ▸ zero
  obtain ⟨y,⟨yl,yb⟩,eq,yr⟩ := reaches_section C (cutSet_sat q) (cutSet_closed nz)
    lc src reg inside ⟨xl,bd⟩ e (le_of_lt xr)
  by_contra bad
  exact out ⟨⟨y,⟨⟨yl,yr⟩,yb⟩,eq⟩,bad⟩

theorem cut_prong_star
    (nz : ∃ x, x ∉ q.zeroLocus) (ps : p ∈ singularSet q)
    (pb : p ∈ cutSet q) (C : ConeCoordinate q p) :
    ∃ (N : Set X) (r : ℝ) (T : Set ℂ), N ∈ 𝓝 p ∧ N ⊆ C.surfaceDomain ∧
      0 < r ∧ T.Finite ∧ (∀ u ∈ T, u^C.n = 1) ∧
      coneMap C '' (N ∩ cutSet q) =
        insert 0 {z : ℂ | ∃ u ∈ T, ∃ t : ℝ, 0 < t ∧ t^C.n < r ∧ z = t*u} := by
  let B := cutSet q
  obtain ⟨O,os,oo,po⟩ := mem_nhds_iff.mp
    ((cut_radial nz ps C).and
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
    obtain ⟨y,⟨yl,yb⟩,eq⟩ := (ray_constant C (cutSet_sat q) (cutSet_closed nz)
      lc src reg inside hu sp tp sr tr).mp hit
    refine ⟨y,⟨⟨yl,?_⟩,yb⟩,eq⟩
    change ‖(coneMap C y)^C.n‖ < r
    rw [eq,mul_pow,hu,mul_one]
    simpa [abs_of_pos tp] using tr

end Teichmuller.Hubbard
