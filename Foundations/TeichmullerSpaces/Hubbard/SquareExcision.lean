/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

module
public import Foundations.TeichmullerSpaces.Hubbard.SquareGerm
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
  [CompactSpace X] [ConnectedSpace X]

theorem excise_one (nz : ∃ x, x ∉ q.zeroLocus) {N : Set X} (op : IsOpen N) (pn : p ∈ N) :
    ∃ B F : Set X, IsOpen B ∧ p ∈ B ∧ closure B ⊆ N ∧ F.Finite ∧
      ∀ x ∈ frontier B, SquareBoundary q Bᶜ F x := by
  obtain ⟨C⟩ := coneCoordinate_of_nonzero nz p
  have clean := ((singularSet_finite nz).sdiff (t := {p})).isClosed.isOpen_compl
  obtain ⟨U,L,uo,pu,lc,ul,src,out,r,rp,low⟩ :=
    C.compact_neighborhood (op.inter clean) (show p ∈ _ from ⟨pn,by simp⟩)
  let t := r/4
  have tp : 0 < t := by unfold t; positivity
  have small : 2*t < r := by unfold t; linarith
  let G := fun x => ConeFan.squareGauge (C.squaredCoord x)
  have ct : ContinuousOn G L :=
    (C.squaredCoord_continuousOn.norm.add
      (continuous_re.comp_continuousOn C.squaredCoord_continuousOn).abs).mono src
  let B := U ∩ G ⁻¹' Iio (2*t)
  have bo : IsOpen B := (ct.mono ul).isOpen_inter_preimage uo isOpen_Iio
  have pb : p ∈ B := ⟨pu,by simpa [G,C.squaredCoord_zero,ConeFan.squareGauge] using tp⟩
  have cl : closure B ⊆ L ∩ G ⁻¹' Iic (2*t) :=
    closure_minimal (fun _ h => ⟨ul h.1,le_of_lt h.2⟩)
      (ct.preimage_isClosed_of_isClosed lc.isClosed isClosed_Iic)
  refine ⟨B,_,bo,pb,fun _ h => (out (cl h).1).1,square_corners_finite C t,?_⟩
  intro x hx
  obtain ⟨xl,le⟩ := cl hx.1
  change G x ≤ 2*t at le
  have xu : x ∈ U := by
    by_contra h
    have l := low x ⟨xl,h⟩
    unfold G ConeFan.squareGauge at le
    linarith [abs_nonneg (C.squaredCoord x).re]
  have ne : x ∉ B := by simpa [bo.interior_eq] using hx.2
  have eq : G x = 2*t := le.antisymm (le_of_not_gt (fun h => ne ⟨xu,h⟩))
  have xp : x ≠ p := fun e => ne (e.symm ▸ pb)
  have xr : x ∉ singularSet q := fun h => (out xl).2 ⟨h,xp⟩
  obtain ⟨_,V,_,f,_,vo,_,v0,_,f0,_,_,_,_,_,nf,_⟩ := regular_local_development xr
  subst x
  obtain ⟨c,hc⟩ := cone_germ C vo nf v0 (src xl) xp
  have level : ConeFan.squareGauge ((0-c)^2) = 2*t := by rw [← hc.self_of_nhds]; exact eq
  refine SquareBoundary.of_gauge vo nf v0 tp level ?_ ?_
  · intro h
    exact ⟨src xl,eq,by rw [hc.self_of_nhds]; exact h⟩
  have cf := nf.hol.continuousOn.continuousAt (vo.mem_nhds v0)
  filter_upwards [hc,cf (uo.mem_nhds xu)] with u e hu
  change ¬(f u ∈ U ∧ ConeFan.squareGauge (C.squaredCoord (f u)) < 2*t) ↔ _
  change f u ∈ U at hu
  rw [e,and_iff_right hu,not_lt]

/-- Remove disjoint open square neighborhoods of the marked points, keeping
the input compact set in the interior. Every frontier point admits a regular
unit coordinate. Away from a finite set the frontier is a single straight edge. -/
theorem square_excision (nz : ∃ x, x ∉ q.zeroLocus) {A : Set X} (kc : IsCompact A)
    (dis : Disjoint A P) :
    ∃ Y F : Set X, IsClosed Y ∧ A ⊆ interior Y ∧ Disjoint Y P ∧ F.Finite ∧
      ∀ x ∈ frontier Y, SquareBoundary q Y F x := by
  classical
  have fin : P.Finite := (singularSet_finite nz).subset subset_union_left
  obtain ⟨V,vo,vsep⟩ := fin.t2_separation
  choose! O F bo po cl ff geom using (fun p (hp : p ∈ P) =>
    excise_one nz ((vo p).2.inter kc.isClosed.isOpen_compl)
      (show p ∈ V p ∩ Aᶜ from ⟨(vo p).1,fun h => disjoint_left.mp dis h hp⟩))
  let H := ⋃ p ∈ P, O p
  let K := ⋃ p ∈ P, closure (O p)
  have ho : IsOpen H := isOpen_biUnion bo
  have inK : closure H ⊆ K := closure_minimal (iUnion₂_mono fun _ _ => subset_closure)
    (fin.isClosed_biUnion fun _ _ => isClosed_closure)
  refine ⟨Hᶜ,⋃ p ∈ P, F p,ho.isClosed_compl,?_,?_,fin.biUnion ff,?_⟩
  · rw [interior_compl]
    intro x hx bad
    obtain ⟨p,hp,m⟩ := mem_iUnion₂.mp (inK bad)
    exact (cl p hp m).2 hx
  · exact disjoint_left.mpr fun p h hp => h (mem_iUnion₂.mpr ⟨p,hp,po p hp⟩)
  rw [frontier_compl]
  intro x hx
  obtain ⟨p,hp,m⟩ := mem_iUnion₂.mp (inK hx.1)
  have xn : x ∉ H := by simpa [ho.interior_eq] using hx.2
  have xf : x ∈ frontier (O p) := ⟨m,fun z =>
    xn (mem_iUnion₂.mpr ⟨p,hp,interior_subset z⟩)⟩
  refine (geom p hp x xf).transfer ?_ (fun y hy => mem_iUnion₂.mpr ⟨p,hp,hy⟩)
  filter_upwards [(vo p).2.mem_nhds (cl p hp m).1] with y hy
  constructor
  · exact fun h a => h (mem_iUnion₂.mpr ⟨p,hp,a⟩)
  intro h a
  obtain ⟨w,hw,z⟩ := mem_iUnion₂.mp a
  by_cases pw : p = w
  · exact h (pw.symm ▸ z)
  exact disjoint_left.mp (vsep hp hw pw) hy (cl w hw (subset_closure z)).1

end Teichmuller.Hubbard
