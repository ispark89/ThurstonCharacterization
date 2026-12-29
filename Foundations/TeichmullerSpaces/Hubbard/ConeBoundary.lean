/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.BoundaryGraph
public import Foundations.RiemannSurfaces.Flat.ConeFan

@[expose] public section
open Surface Surface.FiniteType Set Filter Topology MeasureTheory Complex
open RiemannSurface.Flat
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Teichmuller.Hubbard
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {P J : Set X} {q : QuadraticDifferential P} {h : X ≃ₜ Z} {K : ℝ} {pos : 0 < K}
  {p : X} {B L U : Set X}

def altitude (C : ConeCoordinate q p) (x : X) : ℝ :=
  ‖C.squaredCoord x‖ - (C.squaredCoord x).re

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
theorem altitude_cont (C : ConeCoordinate q p) :
    ContinuousOn (altitude C) C.surfaceDomain :=
  C.squaredCoord_continuousOn.norm.sub
    (Complex.continuous_re.comp_continuousOn C.squaredCoord_continuousOn)

theorem square_alt (w : ℂ) : ‖w^2‖ - (w^2).re = 2*w.im^2 := by
  rw [norm_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq w,mul_re]
  ring

omit [T2Space X] in
theorem cone_germ (C : ConeCoordinate q p) {D : Set ℂ} {f : ℂ → X}
    (op : IsOpen D) (nf : NaturalDevelopment q D f) (hz : (0:ℂ) ∈ D)
    (src : f 0 ∈ C.surfaceDomain) (ne : f 0 ≠ p) :
    ∃ c : ℂ, ∀ᶠ w in 𝓝 (0:ℂ), C.squaredCoord (f w) = (w-c)^2 := by
  apply ConeFan.germ_square (h := C.squaredCoord ∘ f) (C.squaredCoord_ne_zero src ne)
  have ct := nf.hol.continuousOn.continuousAt (op.mem_nhds hz)
  filter_upwards [op.mem_nhds hz,ct (C.surfaceDomain_open.mem_nhds src)] with w hw hs
  exact ⟨C.squaredCoord_analyticAt op nf hw hs,C.squaredCoord_deriv_sq op nf hw hs⟩

omit [T2Space X] in
theorem increase_on_plaque (C : ConeCoordinate q p) (sat : HorizontalSaturated q B)
    {x : X} (hx : x ∈ B) (reg : x ∉ singularSet q) (src : x ∈ C.surfaceDomain)
    (ne : x ≠ p) {N : Set X} (hn : N ∈ 𝓝 x) :
    ∃ y ∈ B ∩ N, altitude C y = altitude C x ∧
      ‖C.squaredCoord x‖ < ‖C.squaredCoord y‖ := by
  obtain ⟨_,V,_,g,_,vo,_,v0,_,g0,_,_,_,_,_,ng,_⟩ := regular_local_development reg
  subst x
  obtain ⟨c,hc⟩ := cone_germ C vo ng v0 src ne
  have ct := ng.hol.continuousOn.continuousAt (vo.mem_nhds v0)
  obtain ⟨r,rp,b⟩ := Metric.eventually_nhds_iff.mp
    (hc.and ((vo.eventually_mem v0).and (show ∀ᶠ w in 𝓝 (0:ℂ), g w ∈ N from ct hn)))
  obtain ⟨t,ht,lt⟩ : ∃ t : ℝ, |t| < r ∧ (-c.re)^2 < (t-c.re)^2 := by
    rcases le_total 0 c.re with h|h
    · exact ⟨-r/2,abs_lt.mpr ⟨by linarith,by linarith⟩,by nlinarith⟩
    · exact ⟨r/2,abs_lt.mpr ⟨by linarith,by linarith⟩,by nlinarith⟩
  have tb : (t:ℂ) ∈ Metric.ball (0:ℂ) r := by simpa [Metric.mem_ball] using ht
  have sub : Metric.ball (0:ℂ) r ⊆ V := fun _ h => (b h).2.1
  refine ⟨g t,⟨sat vo ng (by simp) (((convex_ball _ _).segment_subset
    (Metric.mem_ball_self rp) tb).trans sub) hx,(b tb).2.2⟩,?_,?_⟩
  · unfold altitude
    rw [(b tb).1,hc.self_of_nhds,square_alt,square_alt]
    simp
  · rw [(b tb).1,hc.self_of_nhds,norm_pow,norm_pow,← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply]
    simp only [sub_re,sub_im,zero_re,zero_im,ofReal_re,ofReal_im]
    nlinarith

/-- Each regular point below the cutoff reaches the cutoff at the same
altitude, even when the chart is centered at a simple pole. -/
theorem reaches_section (C : ConeCoordinate q p) (sat : HorizontalSaturated q B)
    (closed : IsClosed B) (lc : IsCompact L) (src : L ⊆ C.surfaceDomain)
    (reg : ∀ x ∈ L, x ≠ p → x ∉ singularSet q)
    {r : ℝ} (inside : ∀ x ∈ L, ‖C.squaredCoord x‖ < r → L ∈ 𝓝 x)
    {x : X} (hx : x ∈ L ∩ B) (ne : x ≠ p) (small : ‖C.squaredCoord x‖ ≤ r) :
    ∃ y ∈ L ∩ B, altitude C y = altitude C x ∧ ‖C.squaredCoord y‖ = r := by
  let F := fun y => ‖C.squaredCoord y‖
  let A := L ∩ B ∩ altitude C ⁻¹' {altitude C x}
  have ac : IsClosed A := ((altitude_cont C).mono
    (inter_subset_left.trans src)).preimage_isClosed_of_isClosed
      (lc.isClosed.inter closed) isClosed_singleton
  have al : A ⊆ L := inter_subset_left.trans inter_subset_left
  have cf : ContinuousOn F L := C.squaredCoord_continuousOn.norm.mono src
  have kc := lc.of_isClosed_subset
    ((cf.mono al).preimage_isClosed_of_isClosed ac (isClosed_Iic (a := r)))
    (inter_subset_left.trans al)
  obtain ⟨y,⟨⟨hy,he⟩,yle⟩,mx⟩ := kc.exists_isMaxOn ⟨x,⟨⟨hx,rfl⟩,small⟩⟩
    (cf.mono (inter_subset_left.trans al))
  refine ⟨y,hy,he,le_antisymm yle ?_⟩
  by_contra! bad
  have pos := (norm_pos_iff.mpr (C.squaredCoord_ne_zero (src hx.1) ne)).trans_le
    (mx (show x ∈ A ∩ F ⁻¹' Iic r from ⟨⟨hx,rfl⟩,small⟩))
  have yp : y ≠ p := by intro e; simp [F,e,C.squaredCoord_zero] at pos
  have n := inside y hy.1 bad
  have ct := cf.continuousAt n
  obtain ⟨z,⟨zb,zl,zr⟩,eq,lt⟩ := increase_on_plaque C sat hy.2
    (reg y hy.1 yp) (src hy.1) yp (inter_mem n (ct (gt_mem_nhds bad)))
  exact lt.not_ge (mx (show z ∈ A ∩ F ⁻¹' Iic r from
    ⟨⟨⟨zl,zb⟩,eq.trans he⟩,le_of_lt zr⟩))

variable {W : Set X} (cover : BoxCover q J W)
  (cl : IsClosed J) (ends : (J \ interior (closure W)).Finite)
include cover cl ends

theorem BoxCover.finite_altitudes (C : ConeCoordinate q p)
    (kc : IsCompact L) (src : L ⊆ C.surfaceDomain)
    (bd : L ⊆ frontier (closure W)) (reg : Disjoint L (singularSet q))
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
  filter_upwards [hc,cover.level_of_finite_ends vo ng v0 cl ends] with w hw lev
  intro wl
  unfold altitude
  rw [hw,hc.self_of_nhds,square_alt,square_alt,sub_im,lev (bd wl),sub_im]

omit cover cl ends [IsManifold 𝓘(ℂ) ω X] in
theorem cone_cutoff [CompactSpace X] [ConnectedSpace X] (nz : ∃ x, x ∉ q.zeroLocus)
    (C : ConeCoordinate q p) :
    ∃ (L : Set X) (r : ℝ), 0 < r ∧ L ∈ 𝓝 p ∧ IsCompact L ∧ L ⊆ C.surfaceDomain ∧
      (∀ x ∈ L, x ≠ p → x ∉ singularSet q) ∧
      ∀ x ∈ L, ‖C.squaredCoord x‖ < r → L ∈ 𝓝 x := by
  obtain ⟨U,L,uo,pu,lc,ul,src,out,r,rp,b⟩ := C.compact_neighborhood
    ((singularSet_finite nz).sdiff (t := {p})).isClosed.isOpen_compl (by simp)
  refine ⟨L,r,rp,mem_of_superset (uo.mem_nhds pu) ul,lc,src,
    fun x hx ne h => out hx ⟨h,ne⟩,?_⟩
  intro x hx small
  exact mem_of_superset (uo.mem_nhds (by
    by_contra bad; exact small.not_ge (b x ⟨hx,bad⟩))) ul

theorem BoxCover.radial [CompactSpace X] [ConnectedSpace X]
    (nz : ∃ x, x ∉ q.zeroLocus) (ps : p ∈ singularSet q) (C : ConeCoordinate q p) :
    ∀ᶠ x in 𝓝 p, x ∈ frontier (closure W) → altitude C x = 0 := by
  obtain ⟨L,r,rp,lp,lc,src,reg,inside⟩ := cone_cutoff nz C
  let K := L ∩ (fun x => ‖C.squaredCoord x‖) ⁻¹' {r} ∩ frontier (closure W)
  have kc : IsCompact K := (lc.of_isClosed_subset
    ((C.squaredCoord_continuousOn.norm.mono src).preimage_isClosed_of_isClosed
      lc.isClosed (isClosed_singleton (x := r))) inter_subset_left).inter_right isClosed_frontier
  have off : Disjoint K (singularSet q) := by
    apply disjoint_left.mpr
    rintro x ⟨⟨xl,xe⟩,_⟩
    apply reg x xl
    change ‖C.squaredCoord x‖ = r at xe
    intro h
    rw [h,C.squaredCoord_zero,norm_zero] at xe
    exact rp.ne xe
  have fin := cover.finite_altitudes cl ends C kc
    (inter_subset_left.trans (inter_subset_left.trans src)) inter_subset_right off ps
  have zero : altitude C p = 0 := by simp [altitude,C.squaredCoord_zero]
  have n := (altitude_cont C).continuousAt (C.surfaceDomain_open.mem_nhds C.surfaceDomain_mem)
  have small := C.squaredCoord_continuousOn.norm.continuousAt
    (C.surfaceDomain_open.mem_nhds C.surfaceDomain_mem)
  filter_upwards [lp,small (gt_mem_nhds (show ‖C.squaredCoord p‖ < r by simpa [C.squaredCoord_zero])),
    n ((fin.sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds (by simp [zero]))] with x xl xr out bd
  by_cases e : x = p
  · exact e ▸ zero
  obtain ⟨y,⟨yl,yb⟩,eq,yr⟩ := reaches_section C (cover.saturated cl ends) isClosed_frontier
    lc src reg inside ⟨xl,bd⟩ e (le_of_lt xr)
  by_contra bad
  exact out ⟨⟨y,⟨⟨yl,yr⟩,yb⟩,eq⟩,bad⟩

end Teichmuller.Hubbard
